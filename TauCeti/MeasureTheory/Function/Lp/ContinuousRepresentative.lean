/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.Topology.MetricSpace.Pseudo.Basic
import TauCeti.Topology.UniformSpace.UniformConvergence.Complete

/-!
# Continuous representatives of `Lᵖ` classes pass to limits

Let `ι : W → Lp E p μ` and `T : W → X →ᵇ F` be continuous maps, and `e : S → W` a map with dense
range. If, for every `ξ : S`, the class `ι (e ξ)`, read through a continuous map `π : E → F`,
agrees almost everywhere with the bounded continuous function `T (e ξ)` along `φ : α → X`, then the
same holds for every point of `W` (`TauCeti.ae_comp_eq_of_denseRange`).

Indeed every point `x` of `W` is the limit of a sequence `e (ξ n)`. Convergence in `Lᵖ` gives a
subsequence along which the representatives of `ι (e (ξ n))` converge almost everywhere to those
of `ι x`, while `T (e (ξ n))` converges uniformly, hence pointwise, to `T x`.

This is how a Sobolev embedding into bounded continuous functions, defined by extension from a
dense subspace of smooth sections, is shown to be the continuous representative of the value of
every element of the Sobolev space.

Without such a map given in advance, a uniform bound on a dense set produces the continuous
representatives themselves (`TauCeti.exists_continuousOn_ae_eq_and_norm_le_of_dense`). Consider a
continuous additive map into `Lᵖ`, a continuous real function `N` on its domain vanishing at `0`,
and a class of functions continuous on a set `s` of full measure, closed under subtraction.
Suppose that the images of a dense set of points have representatives in that class, and that
every such representative of the image of a point `x` is bounded on `s` by `N x`. Then the image
of every point `x` has a representative continuous on `s` and bounded there by `N x`. Applied to
the differences of an approximating sequence, the bound makes the representatives uniformly
Cauchy on `s`; their uniform limit is continuous on `s`, and it represents the image of the limit
point because a subsequence of the classes converges almost everywhere. This is the density step
from a pointwise estimate for smooth functions to a Sobolev embedding into continuous functions
with the same constant (compare Brenner–Scott, Lemma 4.3.4).

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer (2008), Lemma 4.3.4.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace TauCeti

/-- **Continuous representatives pass to limits in `Lᵖ`.** Let `ι : W → Lp E p μ` and
`T : W → X →ᵇ F` be continuous, and `e : S → W` have dense range. If, for every `ξ : S`, the class
`ι (e ξ)` read through the continuous map `π` agrees almost everywhere with `T (e ξ)` along `φ`,
then so does `ι x` with `T x`, for every `x : W`. -/
theorem ae_comp_eq_of_denseRange {α S W X E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [MetricSpace F] [TopologicalSpace W] [FrechetUrysohnSpace W]
    [TopologicalSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)] {e : S → W} (he : DenseRange e)
    {ι : W → Lp E p μ} (hι : Continuous ι) {T : W → X →ᵇ F} (hT : Continuous T) {π : E → F}
    (hπ : Continuous π) {φ : α → X}
    (h : ∀ ξ : S, (fun a ↦ π (ι (e ξ) a)) =ᵐ[μ] fun a ↦ T (e ξ) (φ a)) (x : W) :
    (fun a ↦ π (ι x a)) =ᵐ[μ] fun a ↦ T x (φ a) := by
  obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.1 (he x)
  choose ξ hξ using hy
  have hx : Tendsto (fun n ↦ e (ξ n)) atTop (𝓝 x) := by simpa only [hξ] using hlim
  -- The classes converge in `Lᵖ`, so a subsequence of their representatives converges a.e.
  obtain ⟨ns, hmono, hns⟩ :=
    (tendstoInMeasure_of_tendsto_Lp ((hι.tendsto x).comp hx)).exists_seq_tendsto_ae
  -- The bounded continuous functions converge uniformly, so pointwise.
  have hT' := ((hT.tendsto x).comp hx).comp hmono.tendsto_atTop
  filter_upwards [hns, ae_all_iff.2 fun n ↦ h (ξ (ns n))] with a ha han
  refine tendsto_nhds_unique ((hπ.tendsto _).comp ha) ?_
  exact (((continuous_eval_const (φ a)).tendsto _).comp hT').congr fun n ↦ (han n).symm

/-- **Continuous representatives from bounds on a dense set.** Let `T : X → Lp F p μ` be a
continuous additive map, from a Fréchet–Urysohn additive group with continuous subtraction into
`Lᵖ` with values in a Banach space, and let `N : X → ℝ` be continuous with `N 0 = 0`. Let `P` be
a property of functions, closed under subtraction, held only by functions continuous on a set `s`
that contains `μ`-almost every point. Suppose that whenever `T x` agrees almost everywhere with a
function `f` satisfying `P`, the bound `‖f a‖ ≤ N x` holds at every `a ∈ s`, and that the `x` for
which such an `f` exists are dense. Then for every `x : X`, the class `T x` agrees almost
everywhere with a function continuous on `s` and bounded by `N x` at every point of `s`. -/
theorem exists_continuousOn_ae_eq_and_norm_le_of_dense {α X F 𝓕 : Type*} [MeasurableSpace α]
    [TopologicalSpace α] {μ : Measure α} [AddGroup X] [TopologicalSpace X]
    [ContinuousSub X] [FrechetUrysohnSpace X] [NormedAddCommGroup F] [CompleteSpace F]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] [FunLike 𝓕 X (Lp F p μ)] [AddMonoidHomClass 𝓕 X (Lp F p μ)]
    {T : 𝓕} (hT : Continuous T) {N : X → ℝ} (hN : Continuous N) (hN0 : N 0 = 0)
    {P : (α → F) → Prop} (hPsub : ∀ f g, P f → P g → P (f - g)) {s : Set α}
    (hPs : ∀ f, P f → ContinuousOn f s) (hs : ∀ᵐ a ∂μ, a ∈ s)
    (hbound : ∀ x f, P f → (T x : α → F) =ᵐ[μ] f → ∀ a ∈ s, ‖f a‖ ≤ N x)
    (hdense : Dense {x | ∃ f, P f ∧ (T x : α → F) =ᵐ[μ] f}) (x : X) :
    ∃ g : α → F, ContinuousOn g s ∧ (T x : α → F) =ᵐ[μ] g ∧ ∀ a ∈ s, ‖g a‖ ≤ N x := by
  obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.1 (hdense x)
  choose f hfP hfT using hy
  -- The representatives are uniformly Cauchy on `s`, by the bound applied to differences.
  have hdist (q : ℕ × ℕ) : ∀ a ∈ s, dist (f q.1 a) (f q.2 a) ≤ N (y q.1 - y q.2) := by
    intro a ha
    rw [dist_eq_norm]
    refine hbound _ _ (hPsub _ _ (hfP q.1) (hfP q.2)) ?_ a ha
    rw [map_sub]
    exact (Lp.coeFn_sub _ _).trans ((hfT q.1).sub (hfT q.2))
  have hN' : Tendsto (fun q : ℕ × ℕ ↦ N (y q.1 - y q.2)) (atTop ×ˢ atTop) (𝓝 0) := by
    have hsub := (hlim.comp tendsto_fst).sub (hlim.comp tendsto_snd)
    rw [sub_self] at hsub
    simpa only [hN0, Function.comp_def] using (hN.tendsto 0).comp hsub
  obtain ⟨g, hg⟩ :=
    (uniformCauchySeqOn_of_dist_le hN' (.of_forall hdist)).exists_tendstoUniformlyOn
  refine ⟨g, hg.continuousOn (.of_forall fun n ↦ hPs _ (hfP n)), ?_, fun a ha ↦ ?_⟩
  · -- A subsequence of the classes converges almost everywhere, which identifies the limit.
    obtain ⟨ns, hns, hae⟩ :=
      (tendstoInMeasure_of_tendsto_Lp ((hT.tendsto x).comp hlim)).exists_seq_tendsto_ae
    filter_upwards [hae, hs, ae_all_iff.2 fun n ↦ hfT (ns n)] with a ha has hfa
    exact tendsto_nhds_unique ha
      (((hg.tendsto_at has).comp hns.tendsto_atTop).congr fun n ↦ (hfa n).symm)
  · exact le_of_tendsto_of_tendsto' (hg.tendsto_at ha).norm ((hN.tendsto x).comp hlim)
      fun n ↦ hbound _ _ (hfP n) (hfT n) a ha

end TauCeti

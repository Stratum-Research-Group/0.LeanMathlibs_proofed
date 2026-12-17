import Desingularization.SemistableReduction.OrthonormalFrames.TateAlgebraMembership
import Desingularization.NoetherNormalization.IntegralElements
open Polynomial

universe u

namespace Desingularization.SemistableReduction.AffinoidFrames.IntegralAdjunction

set_option maxHeartbeats 800000 in
theorem exists_aeval_mul_mem_span_of_isIntegral {p : ℕ} {k₀ κ : Type u} [Field k₀] [CharP k₀ p] [Field κ] [Algebra k₀ κ] {m d : ℕ}
    (hN : Desingularization.SemistableReduction.AffinoidFrames.NormalizationFiniteDegreeBound.{u} p) (hFF : Desingularization.SemistableReduction.AffinoidFrames.IsFFinite p k₀) (R : Subalgebra k₀ (MvPolynomial (Fin m) κ))
    (w : Fin m → MvPolynomial (Fin m) κ) (hw : AlgebraicIndependent k₀ w)
    (e0 : Fin d → MvPolynomial (Fin m) κ) (he0 : ∀ i, e0 i ∈ R)
    (hrel : ∀ r ∈ R, ∃ (c0 : Algebra.adjoin k₀ (Set.range w)) (c : Fin d → Algebra.adjoin k₀ (Set.range w)),
      c0 ≠ 0 ∧ c0 • r = ∑ i, c i • e0 i)
    (hint : ∀ r ∈ R, IsIntegral (Algebra.adjoin k₀ (Set.range w)) r) :
    ∃ δ : MvPolynomial (Fin m) k₀, δ ≠ 0 ∧ ∀ r ∈ R,
      MvPolynomial.aeval w δ * r ∈ Submodule.span (Algebra.adjoin k₀ (Set.range w)) (Set.range e0) := by
  classical
  let ι := algebraMap (MvPolynomial (Fin m) κ) (FractionRing (MvPolynomial (Fin m) κ))
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  let w' : Fin m → FractionRing (MvPolynomial (Fin m) κ) := fun i => ι (w i)
  let e' : Fin d → FractionRing (MvPolynomial (Fin m) κ) := fun i => ι (e0 i)
  let K0 : IntermediateField k₀ (FractionRing (MvPolynomial (Fin m) κ)) :=
    IntermediateField.adjoin k₀ (Set.range w')
  have hT0K0 : ∀ r ∈ Algebra.adjoin k₀ (Set.range w), ι r ∈ K0 := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    | algebraMap x =>
      rw [show ι (algebraMap k₀ _ x) = algebraMap k₀ _ x from
        (IsScalarTower.algebraMap_apply k₀ _ _ x).symm]
      exact IntermediateField.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  have hspan : ∀ r ∈ R, ι r ∈ Submodule.span K0 (Set.range e') := by
    intro r hr
    obtain ⟨c0, c, hc0, hc⟩ := hrel r hr
    have hne : ι c0 ≠ 0 := by
      intro h; apply hc0; exact Subtype.ext (hι (by rw [h]; simp))
    have h1 : ι c0 * ι r = ∑ i, ι (c i) * e' i := by
      have := congrArg ι hc
      simpa [Subalgebra.smul_def, map_sum, e'] using this
    have h2 : ι r = ∑ i, (ι (c i) / ι c0) * e' i := by
      calc ι r = (ι c0)⁻¹ * (ι c0 * ι r) := by field_simp
        _ = _ := by
          rw [h1, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [div_eq_mul_inv]; ring
    rw [h2]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hm : ι (c i) / ι c0 ∈ K0 := div_mem (hT0K0 _ (c i).2) (hT0K0 _ c0.2)
    have : (ι (c i) / ι c0) * e' i = (⟨_, hm⟩ : K0) • e' i := rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let SR : Set (FractionRing (MvPolynomial (Fin m) κ)) := ι '' (R : Set (MvPolynomial (Fin m) κ))
  let φ : Algebra.adjoin k₀ (Set.range w) →+* K0 :=
    { toFun := fun t => ⟨ι t, hT0K0 t t.2⟩, map_one' := by ext; simp,
      map_mul' := fun x y => by ext; simp, map_zero' := by ext; simp,
      map_add' := fun x y => by ext; simp }
  have hintK0 : ∀ r ∈ R, IsIntegral K0 (ι r) := fun r hr =>
    Desingularization.FiniteGeneration.NoetherNormalization.isIntegral_map φ ι (fun _ => rfl) (hint r hr)
  have halgSR : ∀ z ∈ SR, IsAlgebraic K0 z := by
    rintro _ ⟨r, hr, rfl⟩; exact (hintK0 r hr).isAlgebraic
  let A : IntermediateField k₀ (FractionRing (MvPolynomial (Fin m) κ)) :=
    (IntermediateField.adjoin K0 SR).restrictScalars k₀
  have hAspan : ∀ a ∈ A, a ∈ Submodule.span K0 (Set.range e') := by
    intro a ha
    rw [IntermediateField.mem_restrictScalars, ← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halgSR, ← Subalgebra.mem_toSubmodule,
      Algebra.adjoin_eq_span] at ha
    refine Submodule.span_le.2 ?_ ha
    have hcl : Submonoid.closure SR ≤ R.toSubmonoid.map (ι : MvPolynomial (Fin m) κ →* _) := by
      rw [Submonoid.closure_le]
      rintro _ ⟨r, hr, rfl⟩
      exact ⟨r, hr, rfl⟩
    rintro z hz
    obtain ⟨r, hr, rfl⟩ := hcl hz
    exact hspan r hr
  have hwA : ∀ i, w' i ∈ A := fun i => by
    rw [IntermediateField.mem_restrictScalars]
    exact IntermediateField.algebraMap_mem (IntermediateField.adjoin K0 SR)
      (⟨w' i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : K0)
  have hRA : ∀ r ∈ R, ι r ∈ A := fun r hr => by
    rw [IntermediateField.mem_restrictScalars]
    exact IntermediateField.subset_adjoin _ _ ⟨r, hr, rfl⟩
  have hw' : AlgebraicIndependent k₀ w' :=
    hw.map' (f := IsScalarTower.toAlgHom k₀ _ (FractionRing (MvPolynomial (Fin m) κ))) hι
  obtain ⟨δ, c, hδ0, hδ⟩ := hN k₀ _ m d w' e' A hFF hw' hwA (fun i => hRA _ (he0 i)) hAspan
  refine ⟨δ, hδ0, fun r hr => ?_⟩
  obtain ⟨n, a, ha, heq⟩ := Desingularization.FiniteGeneration.NoetherNormalization.exists_monic_eq_zero_of_isIntegral _ r (hint r hr)
  have hf : ∀ i, ∃ f : MvPolynomial (Fin m) k₀, MvPolynomial.aeval w f = a i := by
    intro i
    have := ha i
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    exact this
  choose f hf using hf
  have hA : ∀ q : MvPolynomial (Fin m) k₀, ι (MvPolynomial.aeval w q) = MvPolynomial.aeval w' q :=
    fun q => (MvPolynomial.aeval_algebraMap_apply (FractionRing (MvPolynomial (Fin m) κ)) w q).symm
  let N := Finset.univ.sup fun i => (f i).totalDegree
  have hdeg : ∀ i : Fin n, (f i).totalDegree ≤ (n - i) * N := by
    intro i
    have h1 : (f i).totalDegree ≤ N := Finset.le_sup (f := fun i => (f i).totalDegree) (Finset.mem_univ i)
    have h2 : 1 ≤ n - (i : ℕ) := by have := i.2; omega
    calc (f i).totalDegree ≤ N := h1
      _ = 1 * N := (one_mul N).symm
      _ ≤ (n - i) * N := Nat.mul_le_mul_right N h2
  have heqΩ : ι r ^ n + ∑ i, MvPolynomial.aeval w' (f i) * ι r ^ (i : ℕ) = 0 := by
    have := congrArg ι heq
    simp only [map_add, map_sum, map_mul, map_pow, map_zero, ← hf, hA] at this
    exact this
  obtain ⟨g, -, hg⟩ := hδ (ι r) (hRA r hr) N n f hdeg heqΩ
  have hP : MvPolynomial.aeval w δ * r = ∑ i, MvPolynomial.aeval w (g i) * e0 i := by
    apply hι
    simp only [map_mul, map_sum, hA]
    exact hg
  rw [hP]
  refine Submodule.sum_mem _ fun i _ => ?_
  have hm : MvPolynomial.aeval w (g i) ∈ Algebra.adjoin k₀ (Set.range w) := by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨g i, rfl⟩
  have : MvPolynomial.aeval w (g i) * e0 i =
      (⟨_, hm⟩ : Algebra.adjoin k₀ (Set.range w)) • e0 i := rfl
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end Desingularization.SemistableReduction.AffinoidFrames.IntegralAdjunction

import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.Strata.MultiplicityOneOverPerfectField
import Desingularization.SemistableReduction.SncBlowups.RadicalOfProductDivPow
import Desingularization.SemistableReduction.SncBlowups.LocalPrincipalGeneration
open scoped BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalCrossingsBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.NormalCrossings
universe u
section
variable {kk K K' : Type u} [Field kk] [Field K] [Algebra kk K] [Field K'] [Algebra kk K']

theorem spanIn_singleton_subset {R : Subalgebra kk K} {ϖ : K} (h : ϖ ∈ R) : (Desingularization.LogRegularModels.spanIn R {ϖ} : Set K) ⊆ R := by
  intro x hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (show x ∈ Submodule.span R {ϖ} from hx)
  exact Subalgebra.mul_mem _ c.2 h

variable {r : ℕ}
theorem monomial_add (e : Fin r → Kˣ) (x y : Fin r → ℤ) : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (x + y) = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e x * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e y := by
  simp only [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem monomial_ne_zero (e : Fin r → Kˣ) (x : Fin r → ℤ) : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e x ≠ 0 := by
  simp only [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial]; exact Units.ne_zero _

theorem monomial_single (e : Fin r → Kˣ) (i : Fin r) : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (Pi.single i 1) = e i := by
  classical
  simp only [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial]
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]; simp

theorem exists_pow_eq_mul_of_mem_monomials {R : Subalgebra kk K} {ϖ m : K} (hm : m ∈ Desingularization.LogRegularModels.monomials (fun _ => Desingularization.LogRegularModels.spanIn R {ϖ}) R) :
    ∃ (n : ℕ) (w : K), w ∈ R ∧ ϖ ^ n = w * m := by
  obtain ⟨-, n, hn⟩ := hm.2.2 (Submodule.subset_span (Set.mem_singleton ϖ))
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (show ϖ ^ n ∈ Submodule.span R {m} from hn)
  exact ⟨n, c, c.2, hc.symm⟩

theorem mem_monomials_of_pow_eq_mul {R : Subalgebra kk K} {ϖ m w : K} {n : ℕ} (hϖR : ϖ ∈ R) (hϖ0 : ϖ ≠ 0) (hm : m ∈ R) (hw : w ∈ R)
    (h : ϖ ^ n = w * m) : m ∈ Desingularization.LogRegularModels.monomials (fun _ => Desingularization.LogRegularModels.spanIn R {ϖ}) R := by
  have hm0 : m ≠ 0 := fun h0 => pow_ne_zero n hϖ0 (by rw [h, h0, mul_zero])
  refine ⟨hm, hm0, fun f hf => ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalCrossingsBlowup.spanIn_singleton_subset hϖR hf, n, ?_⟩⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (show f ∈ Submodule.span R {ϖ} from hf)
  show (c • ϖ) ^ n ∈ (Submodule.span R {m} : Set K)
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  refine ⟨⟨(c : K) ^ n * w, Subalgebra.mul_mem _ (Subalgebra.pow_mem _ c.2 n) hw⟩, ?_⟩
  rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, mul_pow, h]; ring

theorem not_isUnitIn_residueImage_of_mem_nonUnits {R ξ : Subalgebra kk K} {ρ : ξ →ₐ[kk] K'} (hρ : Desingularization.SemistableReduction.SingularLocusIdeals.IsResidueMap ξ ρ) (hRξ : R ≤ ξ) (hRl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) {e : K}
    (he : e ∈ Desingularization.LogRegularModels.nonUnits R) : ¬ Desingularization.LogRegularModels.IsUnitIn (Desingularization.SemistableReduction.SingularLocusIdeals.residueImage ρ R) (ρ ⟨e, hRξ he.1⟩) := by
  intro h
  obtain ⟨s, hsR, hs⟩ := Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartBlowupSnc.mem_residueImage.1 h.2.2
  have h0 : ρ (1 - s * ⟨e, hRξ he.1⟩) = 0 := by
    rw [map_sub, map_one, map_mul, hs, inv_mul_cancel₀ h.2.1, sub_self]
  have hn : ¬ Desingularization.LogRegularModels.IsUnitIn ξ (1 - (s : K) * e) := (hρ.2 _).1 h0
  rcases hRl ((s : K) * e) (R.mul_mem hsR he.1) with h1 | h1
  · exact he.2 (Desingularization.SemistableReduction.SingularLocusIdeals.SncOfFiniteCoverBlowup.isUnitIn_right_of_isUnitIn_mul hsR he.1 h1)
  · exact hn (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartBlowupSnc.isUnitIn_of_le hRξ h1)

theorem isUnitIn_mul_inv_prod_monomialBase_of_residueImage (hMonomialDivisorUnitMul : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial kk) (hMonoidMonomialsAreMonomial : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonoidMonomialsAreMonomial kk) (hMonomialUnitExponentZero : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialUnitExponentZero kk) {R ξ : Subalgebra kk K} {ρ : ξ →ₐ[kk] K'}
    (hρ : Desingularization.SemistableReduction.SingularLocusIdeals.IsResidueMap ξ ρ) (hRξ : R ≤ ξ) (hRl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R) (hT : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint (Desingularization.SemistableReduction.SingularLocusIdeals.residueImage ρ R)) {ϖ : K} (hϖR : ϖ ∈ R) (hϖU : Desingularization.LogRegularModels.IsUnitIn ξ ϖ)
    (C : Desingularization.LogRegularModels.LogCoordinates R (Desingularization.LogRegularModels.spanIn R {ϖ})) (hQ : ∀ x, x ∈ C.Q ↔ ∀ i, 0 ≤ x i)
    (C' : Desingularization.LogRegularModels.LogCoordinates (Desingularization.SemistableReduction.SingularLocusIdeals.residueImage ρ R) (Desingularization.LogRegularModels.spanIn (Desingularization.SemistableReduction.SingularLocusIdeals.residueImage ρ R) {ρ ⟨ϖ, hϖU.1⟩})) (hQ' : ∀ x, x ∈ C'.Q ↔ ∀ i, 0 ≤ x i)
    (hu' : Desingularization.LogRegularModels.IsUnitIn (Desingularization.SemistableReduction.SingularLocusIdeals.residueImage ρ R) (ρ ⟨ϖ, hϖU.1⟩ * (∏ i, (C'.e i : K'))⁻¹)) : Desingularization.LogRegularModels.IsUnitIn R (ϖ * (∏ i, (C.e i : K))⁻¹) := by
  classical
  have hϖ0 := hϖU.2.1
  have hρϖ0 : ρ ⟨ϖ, hϖU.1⟩ ≠ 0 := fun h => (hρ.2 _).1 h hϖU
  have hρϖT : ρ ⟨ϖ, hϖU.1⟩ ∈ Desingularization.SemistableReduction.SingularLocusIdeals.residueImage ρ R := Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartBlowupSnc.mem_residueImage.2 ⟨_, hϖR, rfl⟩
  have hm : ϖ ∈ Desingularization.LogRegularModels.monomials (fun _ => Desingularization.LogRegularModels.spanIn R {ϖ}) R :=
    ⟨hϖR, hϖ0, fun f hf => ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalCrossingsBlowup.spanIn_singleton_subset hϖR hf, 1, by rw [pow_one]; exact hf⟩⟩
  obtain ⟨a, haQ, hau⟩ := hMonomialDivisorUnitMul K (fun _ => Desingularization.LogRegularModels.spanIn R {ϖ}) R hR C ϖ hm
  have ha := (hQ a).1 haQ
  have hsing : ∀ i, (Pi.single i 1 : Fin C.r → ℤ) ∈ C.Q := fun i => (hQ _).2 fun j => by
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  have hsne : ∀ i, (Pi.single i 1 : Fin C.r → ℤ) ≠ 0 := fun i h => by
    have := congrFun h i; simp at this
  have heM : ∀ i, (C.e i : K) ∈ Desingularization.LogRegularModels.monomials (fun _ => Desingularization.LogRegularModels.spanIn R {ϖ}) R ∧ (C.e i : K) ∈ Desingularization.LogRegularModels.nonUnits R := fun i => by
    have := hMonoidMonomialsAreMonomial K (fun _ => Desingularization.LogRegularModels.spanIn R {ϖ}) R hR (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalCrossingsBlowup.spanIn_singleton_subset hϖR) C _ (hsing i)
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalCrossingsBlowup.monomial_single] at this
    exact ⟨this.1, this.2.2 (hsne i)⟩
  have hapos : ∀ i, 1 ≤ a i := by
    intro i
    obtain ⟨n, w, hw, hnw⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalCrossingsBlowup.exists_pow_eq_mul_of_mem_monomials (heM i).1
    have hwM : w ∈ Desingularization.LogRegularModels.monomials (fun _ => Desingularization.LogRegularModels.spanIn R {ϖ}) R :=
      Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalCrossingsBlowup.mem_monomials_of_pow_eq_mul hϖR hϖ0 hw (heM i).1.1 (by rw [hnw, mul_comm])
    obtain ⟨b, hbQ, hbu⟩ := hMonomialDivisorUnitMul K (fun _ => Desingularization.LogRegularModels.spanIn R {ϖ}) R hR C w hwM
    have h1 : Desingularization.LogRegularModels.IsUnitIn R (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e (n • a) / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e (b + Pi.single i 1)) := by
      have e1 : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e (n • a) / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e (b + Pi.single i 1) =
          (w / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e b) * ((ϖ / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a) ^ n)⁻¹ := by
        rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_nsmul_exponent, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalCrossingsBlowup.monomial_add, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalCrossingsBlowup.monomial_single, div_pow, inv_div, hnw]
        have := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalCrossingsBlowup.monomial_ne_zero C.e a; have := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalCrossingsBlowup.monomial_ne_zero C.e b; have := hwM.2.1; have := (C.e i).ne_zero
        field_simp
      rw [e1]
      refine Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialUnits.isUnit_mul hbu (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialUnits.isUnit_inv ?_)
      have h9 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_finset_prod (Finset.range n) (fun _ => ϖ / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a) (fun _ _ => hau)
      rwa [Finset.prod_const, Finset.card_range] at h9
    have h2 := congrFun (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialUnits.eq_of_isUnit_div_laurentMonomial hMonomialUnitExponentZero hR C h1) i
    have hb0 := (hQ b).1 hbQ i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.single_eq_same, nsmul_eq_mul] at h2
    by_contra hlt
    have h0 : a i = 0 := le_antisymm (by omega) (ha i)
    rw [h0, mul_zero] at h2
    omega
  have heξ : ∀ i, (C.e i : K) ∈ ξ := fun i => hRξ (heM i).1.1
  have hēM : ∀ i, ρ ⟨C.e i, heξ i⟩ ∈ Desingularization.LogRegularModels.monomials (fun _ => Desingularization.LogRegularModels.spanIn (Desingularization.SemistableReduction.SingularLocusIdeals.residueImage ρ R) {ρ ⟨ϖ, hϖU.1⟩}) (Desingularization.SemistableReduction.SingularLocusIdeals.residueImage ρ R) := by
    intro i
    obtain ⟨n, w, hw, hnw⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalCrossingsBlowup.exists_pow_eq_mul_of_mem_monomials (heM i).1
    refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalCrossingsBlowup.mem_monomials_of_pow_eq_mul (n := n) (w := ρ ⟨w, hRξ hw⟩) hρϖT hρϖ0 (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartBlowupSnc.mem_residueImage.2 ⟨_, (heM i).1.1, rfl⟩)
      (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartBlowupSnc.mem_residueImage.2 ⟨_, hw, rfl⟩) ?_
    rw [← map_pow, ← map_mul]
    exact congrArg ρ (Subtype.ext hnw)
  let ē : Fin C.r → K'ˣ := fun i => Units.mk0 (ρ ⟨C.e i, heξ i⟩) (hēM i).2.1
  have hb : ∀ i, ∃ q ∈ C'.Q, Desingularization.LogRegularModels.IsUnitIn (Desingularization.SemistableReduction.SingularLocusIdeals.residueImage ρ R) ((ē i : K') / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e q) := fun i =>
    hMonomialDivisorUnitMul K' (fun _ => Desingularization.LogRegularModels.spanIn (Desingularization.SemistableReduction.SingularLocusIdeals.residueImage ρ R) {ρ ⟨ϖ, hϖU.1⟩}) (Desingularization.SemistableReduction.SingularLocusIdeals.residueImage ρ R) hT C' _ (hēM i)
  choose b hbQ hbu using hb
  have hbn : ∀ i j, 0 ≤ b i j := fun i => (hQ' _).1 (hbQ i)
  have hϖ' : Desingularization.LogRegularModels.IsUnitIn (Desingularization.SemistableReduction.SingularLocusIdeals.residueImage ρ R) (ρ ⟨ϖ, hϖU.1⟩ / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial ē a) := by
    have h1 := Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartBlowupSnc.isUnitIn_residueImage hρ hRξ (w := ⟨ϖ / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a, hRξ hau.1⟩) hau
    have h2 : (⟨ϖ / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a, hRξ hau.1⟩ : ξ) * ∏ i, (⟨C.e i, heξ i⟩ : ξ) ^ (a i).toNat = ⟨ϖ, hϖU.1⟩ := by
      apply Subtype.ext
      simp only [MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
      rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_eq_prod_pow_toNat C.e a ha]
      have := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalCrossingsBlowup.monomial_ne_zero C.e a
      field_simp
    have h3 : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial ē a = ρ (∏ i, (⟨C.e i, heξ i⟩ : ξ) ^ (a i).toNat) := by
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_eq_prod_pow_toNat ē a ha, map_prod]
      exact Finset.prod_congr rfl fun i _ => by rw [map_pow]; rfl
    have h4 : ρ ⟨ϖ, hϖU.1⟩ / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial ē a = ρ ⟨ϖ / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a, hRξ hau.1⟩ := by
      rw [div_eq_iff (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalCrossingsBlowup.monomial_ne_zero ē a), h3, ← map_mul, h2]
    rw [h4]; exact h1
  have hs := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_div_laurentMonomial_sum_smul ē C'.e a ha b hϖ' (fun i _ => hbu i)
  have hs1 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.eq_one_of_isUnitIn_div_laurentMonomial hMonomialUnitExponentZero hT hρϖ0 C' hu' _ hs
  have hone : ∀ i, a i = 1 := by
    intro i
    have hbi : ∃ j, 1 ≤ b i j := by
      by_contra hcon
      push Not at hcon
      have hb0 : b i = 0 := funext fun j => le_antisymm (by have := hcon j; show b i j ≤ 0; omega) (hbn i j)
      have hU := hbu i
      rw [hb0] at hU
      have h1 : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e 0 = 1 := by simp [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial]
      rw [h1, div_one] at hU
      exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalCrossingsBlowup.not_isUnitIn_residueImage_of_mem_nonUnits hρ hRξ hRl (heM i).2 hU
    obtain ⟨j, hj⟩ := hbi
    have hsum : (∑ i, ((a i).toNat : ℤ) * b i j) = 1 := by
      have := congrFun hs1 j
      simpa [Finset.sum_apply, nsmul_eq_mul] using this
    have hle : ((a i).toNat : ℤ) * b i j ≤ ∑ i, ((a i).toNat : ℤ) * b i j :=
      Finset.single_le_sum (f := fun i => ((a i).toNat : ℤ) * b i j) (fun i _ => mul_nonneg (by omega) (hbn i j))
        (Finset.mem_univ i)
    have hai : ((a i).toNat : ℤ) = a i := Int.toNat_of_nonneg (ha i)
    rw [hsum, hai] at hle
    have := hapos i
    nlinarith
  have haeq : a = fun _ => 1 := funext hone
  rw [haeq, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_one, div_eq_mul_inv] at hau
  exact hau
end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalCrossingsBlowup

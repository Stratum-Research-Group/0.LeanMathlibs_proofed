import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.PMonomialResidueBasis
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.LogChartRing
import Desingularization.LogResolution.LogChartAlgebra.UnitJacobianParameters
import Desingularization.CommutativeAlgebra.MonomialRowMatrix
import Desingularization.LogResolution.LogChartAlgebra.LocalSubrings
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PIndependentReparametrization

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness IsLocalRing Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing Desingularization.LogResolution.BirationalAlgebra.LogCharts.GoodLogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonomialMatrix
  Desingularization.LogResolution.Patching.ResolutionConditions

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem coe_mem_nonUnits_iff {R : Subalgebra k K} [IsLocalRing R] (x : R) :
    (x : K) ∈ Desingularization.LogRegularModels.nonUnits R ↔ x ∈ maximalIdeal R := by
  rw [mem_maximalIdeal, mem_nonunits_iff, ← Desingularization.LogResolution.BirationalAlgebra.LocalSubrings.isUnitIn_coe_iff_isUnit]
  exact ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩

theorem spanIn_subset_nonUnits {R : Subalgebra k K} [IsLocalRing R] {T : Set K} (hT : T ⊆ Desingularization.LogRegularModels.nonUnits R) :
    Desingularization.LogRegularModels.spanIn R T ⊆ Desingularization.LogRegularModels.nonUnits R := by
  let M : Submodule R K := Submodule.map (Algebra.linearMap R K) (maximalIdeal R)
  have hM : ∀ x : K, x ∈ M ↔ x ∈ Desingularization.LogRegularModels.nonUnits R := by
    intro x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (coe_mem_nonUnits_iff y).2 hy
    · intro hx
      exact ⟨⟨x, hx.1⟩, (coe_mem_nonUnits_iff ⟨x, hx.1⟩).1 hx, rfl⟩
  have hle : Submodule.span R T ≤ M := Submodule.span_le.2 fun x hx => (hM x).2 (hT hx)
  intro x hx
  exact (hM x).1 (hle hx)

theorem coe_mem_spanIn_of_mem_span {R : Subalgebra k K} (G : Set R) {x : R} (hx : x ∈ Ideal.span G) :
    (x : K) ∈ Desingularization.LogRegularModels.spanIn R (Subtype.val '' G) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have : ((a • x : R) : K) = a • (x : K) := rfl
    rw [Desingularization.LogRegularModels.spanIn, SetLike.mem_coe, this]
    exact Submodule.smul_mem _ _ hx

theorem mul_mem_nonUnits_of_isUnitIn {R : Subalgebra k K} {u x : K} (hu : Desingularization.LogRegularModels.IsUnitIn R u) (hx : x ∈ Desingularization.LogRegularModels.nonUnits R) : u * x ∈ Desingularization.LogRegularModels.nonUnits R := by
  refine ⟨R.mul_mem hu.1 hx.1, fun h => hx.2 ?_⟩
  have : x = u⁻¹ * (u * x) := by rw [← mul_assoc, inv_mul_cancel₀ hu.2.1, one_mul]
  rw [this]; exact isUnitIn_mul (isUnitIn_inv hu) h

theorem exists_sum_pMonomial_sub_mem {p : ℕ} [hp : Fact p.Prime] [CharP k p] {A : Subalgebra k K} {P : Ideal A} (hP : P.IsPrime)
    {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K}
    (hLG : IsGeneratedByPthPowersAndMonomials A e Q y W) {sg : ℕ} (g : Fin sg → Fin r → ℤ)
    (hgU : ∀ l, Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A P) (laurentMonomial e (g l)))
    (hspan : ∀ a ∈ Q, Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A P) (laurentMonomial e a) → ∃ m : Fin sg → ℤ, a = ∑ l, m l • g l)
    (hmonoR : ∀ a ∈ Q, laurentMonomial e a ∈ Desingularization.LogRegularModels.localizationAt A P)
    (z : Fin sg ⊕ Fin c ⊕ Fin d → Desingularization.LogRegularModels.localizationAt A P)
    (hz : ∀ j, (z j : K) = Sum.elim (fun l => laurentMonomial e (g l)) (Sum.elim y W) j)
    (I : Ideal (Desingularization.LogRegularModels.localizationAt A P)) (hItop : I ≠ ⊤)
    (hIgen : ∀ a (ha : a ∈ Q), ¬ Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A P) (laurentMonomial e a) → (⟨laurentMonomial e a, hmonoR a ha⟩ : Desingularization.LogRegularModels.localizationAt A P) ∈ I) :
    ∀ f : Desingularization.LogRegularModels.localizationAt A P, ∃ a : ((Fin sg ⊕ Fin c ⊕ Fin d) → Fin p) → Desingularization.LogRegularModels.localizationAt A P,
      f - ∑ J, pMonomial p z J * a J ^ p ∈ I := by
  classical
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : CharP (Desingularization.LogRegularModels.localizationAt A P) p := charP_of_injective_algebraMap (algebraMap k (Desingularization.LogRegularModels.localizationAt A P)).injective p
  have : CharP (Desingularization.LogRegularModels.localizationAt A P ⧸ I) p := charP_quotient I hItop
  have hAR : A ≤ Desingularization.LogRegularModels.localizationAt A P := Desingularization.LogResolution.Patching.ResolutionConditions.le_localizationAt A P
  let mk := Ideal.Quotient.mk I
  let Scl : Subring (Desingularization.LogRegularModels.localizationAt A P ⧸ I) :=
    Subring.closure (Set.range (fun x => x ^ p) ∪ Set.range (fun j => mk (z j)))
  let T' : Subring (Desingularization.LogRegularModels.localizationAt A P) := Scl.comap mk
  let T'' : Subring K := T'.map (Desingularization.LogRegularModels.localizationAt A P).val.toRingHom
  have memT'' : ∀ x : Desingularization.LogRegularModels.localizationAt A P, x ∈ T' → (x : K) ∈ T'' := fun x hx => ⟨x, hx, rfl⟩
  have memT' : ∀ x : Desingularization.LogRegularModels.localizationAt A P, (x : K) ∈ T'' → x ∈ T' := by
    rintro x ⟨x', hx', he⟩
    have : x' = x := Subtype.ext he
    rwa [← this]
  have hpow : ∀ x : Desingularization.LogRegularModels.localizationAt A P, x ^ p ∈ T' := fun x =>
    Subring.subset_closure (Or.inl ⟨mk x, by simp [mk]⟩)
  have hzT : ∀ j, z j ∈ T' := fun j => Subring.subset_closure (Or.inr ⟨j, rfl⟩)
  have hIT : ∀ x ∈ I, x ∈ T' := fun x hx => by
    show mk x ∈ Scl
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hx]; exact Scl.zero_mem
  have hpowK : ∀ x : K, x ∈ Desingularization.LogRegularModels.localizationAt A P → x ^ p ∈ T'' := fun x hx => by
    have := memT'' _ (hpow ⟨x, hx⟩)
    simpa using this
  have hinv : ∀ x : K, Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A P) x → x ∈ T'' → x⁻¹ ∈ T'' := by
    intro x hu hx
    have e1 : x⁻¹ = x ^ (p - 1) * x⁻¹ ^ p := by
      have hpx : x ^ p = x ^ (p - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
      rw [inv_pow, hpx, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hu.2.1), one_mul]
    rw [e1]
    exact T''.mul_mem (T''.pow_mem hx _) (hpowK _ hu.2.2)
  have hzpow : ∀ x : K, Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A P) x → x ∈ T'' → ∀ m : ℤ, x ^ m ∈ T'' := by
    intro x hu hx m
    cases m with
    | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact T''.pow_mem hx _
    | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact T''.pow_mem (hinv x hu hx) _
  have hgT : ∀ l, laurentMonomial e (g l) ∈ T'' := fun l => by
    have := memT'' _ (hzT (Sum.inl l))
    rwa [hz] at this
  have hgens : ∀ x ∈ ({x | ∃ a ∈ A, x = a ^ ringExpChar K} ∪ {f | ∃ a ∈ Q, f = laurentMonomial e a} ∪
      Set.range y ∪ Set.range W), x ∈ T'' := by
    rw [ringExpChar.eq K p]
    rintro x (((⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact hpowK a (hAR ha)
    · by_cases hu : Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A P) (laurentMonomial e a)
      · obtain ⟨m, rfl⟩ := hspan a ha hu
        rw [← laurentMonomial_prod_zpow]
        unfold laurentMonomial
        rw [Units.coe_prod]
        refine T''.prod_mem fun l _ => ?_
        rw [Units.val_zpow_eq_zpow_val]
        exact hzpow _ (hgU l) (hgT l) _
      · exact memT'' _ (hIT _ (hIgen a ha hu))
    · have := memT'' _ (hzT (Sum.inr (Sum.inl i)))
      rwa [hz] at this
    · have := memT'' _ (hzT (Sum.inr (Sum.inr i)))
      rwa [hz] at this
  have hAT : ∀ x ∈ A, x ∈ T'' := fun x hx =>
    (Subring.closure_le.2 hgens) (hLG hx)
  intro f
  have hfT : f ∈ T' := by
    apply memT'
    obtain ⟨a, b, hb, he⟩ := (Desingularization.LogResolution.Patching.ResolutionConditions.mem_localizationAt hP).1 f.2
    have hbU := Desingularization.LogResolution.Patching.ResolutionConditions.isUnitIn_localizationAt (p := P) hb
    have e2 : (f : K) = a * (b : K) ^ (p - 1) * ((b : K)⁻¹) ^ p := by
      rw [he, div_eq_mul_inv, mul_assoc]
      congr 1
      have hpx : (b : K) ^ p = (b : K) ^ (p - 1) * b := by
        rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
      rw [inv_pow, hpx, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hbU.2.1), one_mul]
    rw [e2]
    exact T''.mul_mem (T''.mul_mem (hAT _ a.2) (T''.pow_mem (hAT _ b.2) _)) (hpowK _ hbU.2.2)
  obtain ⟨cb, hcb⟩ := subring_closure_subset_pMonomialSumSet (fun j => mk (z j)) hfT
  let a : ((Fin sg ⊕ Fin c ⊕ Fin d) → Fin p) → Desingularization.LogRegularModels.localizationAt A P :=
    fun J => (Ideal.Quotient.mk_surjective (cb J)).choose
  refine ⟨a, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum_pMonomial_mul_pow, sub_eq_zero]
  change mk f = _
  rw [hcb]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [(Ideal.Quotient.mk_surjective (cb J)).choose_spec]

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PIndependentReparametrization

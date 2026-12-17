import Foliation.Curves.LocalToGlobal.IntegralityOverSubalgebra
import Foliation.Curves.LocalToGlobal.NormalizationState
import Foliation.Curves.GlobalStep.CotangentNilpotenceSubalgebra

universe u

namespace Foliation.Curves.LocalToGlobal

open Polynomial LocalToGlobal Statement.CompleteModels GlobalStep IsLocalRing

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]

def normalizationEquivIntegralClosure (y : Subalgebra k K) : integralClosure (subalgebraInExtension (L := L) y) L ≃+* normalizationInExtension (L := L) y where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem isIntegralOverSubalgebra_algEquiv (y : Subalgebra k K) (σ : L ≃ₐ[K] L) {x : L} (hx : IsIntegralOverSubalgebra y x) : IsIntegralOverSubalgebra y (σ x) :=
  isIntegralOverSubalgebra_map y σ.toAlgHom hx

theorem sub_nonunit_of_mem_inertia (y : Subalgebra k K) (M : Ideal (normalizationInExtension (L := L) y)) (hMp : M.IsPrime)
    (σ : L ≃ₐ[K] L) (hσ : ∀ x z : normalizationInExtension (L := L) y, (z : L) = σ x → z - x ∈ M)
    (x : L) (hx : x ∈ Desingularization.LogRegularModels.localizationAt (normalizationInExtension (L := L) y) M) :
    HasNoInverseIn (Desingularization.LogRegularModels.localizationAt (normalizationInExtension (L := L) y) M).toSubring (σ x - x) := by
  have hx' : x ∈ (Desingularization.LogRegularModels.localizationAt (normalizationInExtension (L := L) y) M : Set L) := hx
  rw [coe_localizationAt_eq_fractions] at hx'
  obtain ⟨a, b, hb, rfl⟩ := hx'
  intro t ht heq
  have ht' : t ∈ (Desingularization.LogRegularModels.localizationAt (normalizationInExtension (L := L) y) M : Set L) := ht
  rw [coe_localizationAt_eq_fractions] at ht'
  obtain ⟨c, e, he, rfl⟩ := ht'
  let sa : normalizationInExtension (L := L) y := ⟨σ a, (mem_normalizationInExtension_iff y _).2 (isIntegralOverSubalgebra_algEquiv y σ ((mem_normalizationInExtension_iff y _).1 a.2))⟩
  let sb : normalizationInExtension (L := L) y := ⟨σ b, (mem_normalizationInExtension_iff y _).2 (isIntegralOverSubalgebra_algEquiv y σ ((mem_normalizationInExtension_iff y _).1 b.2))⟩
  have hA : sa - a ∈ M := hσ a sa rfl
  have hB : sb - b ∈ M := hσ b sb rfl
  have hb0 : (b : L) ≠ 0 := coe_ne_zero_of_not_mem_ideal b hb
  have he0 : (e : L) ≠ 0 := coe_ne_zero_of_not_mem_ideal e he
  have hsb0 : σ (b : L) ≠ 0 := by rw [_root_.map_ne_zero]; exact hb0
  have key : ((sa * b - a * sb) * c : normalizationInExtension (L := L) y) = sb * b * e := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_sub]
    show (σ a * b - a * σ b) * c = σ b * b * e
    rw [map_div₀] at heq
    field_simp at heq
    linear_combination heq
  have h1 : sa * b - a * sb ∈ M := by
    have : sa * b - a * sb = (sa - a) * b - a * (sb - b) := by ring
    rw [this]; exact M.sub_mem (M.mul_mem_right _ hA) (M.mul_mem_left _ hB)
  have h2 : sb * b * e ∈ M := key ▸ M.mul_mem_right _ h1
  rcases hMp.mem_or_mem h2 with h3 | h3
  · rcases hMp.mem_or_mem h3 with h4 | h4
    · apply hb
      have : b = sb - (sb - b) := by ring
      rw [this]; exact M.sub_mem h4 hB
    · exact hb h4
  · exact he h3

end Foliation.Curves.LocalToGlobal

namespace Foliation.Curves.LocalToGlobal

open Polynomial LocalToGlobal Statement.CompleteModels GlobalStep IsLocalRing

variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]
  {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]

theorem kummerMonomial_neg_eq_inv_prod_zpow {r : ℕ} (n : Fin r → L) (c0 : Fin r → ℤ) :
    kummerMonomial n (-c0) = (∏ i, n i ^ c0 i)⁻¹ := by
  unfold kummerMonomial
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.neg_apply, zpow_neg]

theorem kummerCoverData_of_maximalIdeal_data (D : Derivation k K K) (y : Subalgebra k K) (l fπ : K) {r m : ℕ} (hm1 : 1 ≤ m)
    (n : Fin r → L) (g : Fin r → K) (hg : ∀ i, g i ∈ y) (hn : ∀ i, n i ^ m = algebraMap K L (g i))
    (hn0 : ∀ i, n i ≠ 0) (ζ : L) (hζ : IsPrimitiveRoot ζ m)
    (hgen : IntermediateField.adjoin K (insert ζ (Set.range n)) = ⊤)
    (M : Ideal (normalizationInExtension (L := L) y)) (hMm : M.IsMaximal)
    (a : Fin r → ℕ) (c0 : Fin r → ℤ) (ha : ∀ i, 0 < a i)
    (hV : KummerVeryGoodDataAt D l fπ n a c0 (normalizationInExtension (L := L) y) M)
    (I : Subgroup (L ≃ₐ[K] L)) (hIfin : Finite I)
    (hI : ∀ σ ∈ I, ∀ x z : normalizationInExtension (L := L) y, (z : L) = σ x → z - x ∈ M)
    (hM : ∀ b, kummerMonomial n b ∈ Set.range (algebraMap K L) ↔ b ∈ kummerCharacterKernel hn0 I) :
    Nonempty (KummerCoverData k K y D l fπ L) := by
  obtain ⟨-, ⟨u, hu0, hu, hu', hfu⟩, hreg, hnS, hrsp, hv4⟩ := hV
  let S := Desingularization.LogRegularModels.localizationAt (normalizationInExtension (L := L) y) M
  have hOt : ∃ M' : Ideal (integralClosure (y.map (IsScalarTower.toAlgHom k K L)) L), M'.IsMaximal ∧
      (S : Set L) = {x | ∃ a b : integralClosure (y.map (IsScalarTower.toAlgHom k K L)) L, b ∉ M' ∧
        x = (a : L) / (b : L)} := by
    refine ⟨M.comap (normalizationEquivIntegralClosure (L := L) y).toRingHom, Ideal.comap_isMaximal_of_surjective _
      (normalizationEquivIntegralClosure (L := L) y).surjective, ?_⟩
    rw [coe_localizationAt_eq_fractions]
    ext x
    constructor
    · rintro ⟨a, b, hb, rfl⟩
      exact ⟨(normalizationEquivIntegralClosure (L := L) y).symm a, (normalizationEquivIntegralClosure (L := L) y).symm b,
        by rw [Ideal.mem_comap]; simpa using hb, rfl⟩
    · rintro ⟨a, b, hb, rfl⟩
      exact ⟨normalizationEquivIntegralClosure (L := L) y a, normalizationEquivIntegralClosure (L := L) y b, hb, rfl⟩
  refine ⟨⟨r, m, hm1, n, fun i => ⟨g i, hg i, hn i⟩, hn0, ζ, hζ, hgen, S, hOt, hreg, hnS, hrsp, I,
    hIfin, fun σ hσ x hx => sub_nonunit_of_mem_inertia y M hMm.isPrime σ (hI σ hσ) x hx, hM, c0, ?_, a, ha,
    ⟨u, hu, hu0, hu', hfu⟩⟩⟩
  intro DL hDL
  obtain ⟨hp, hlog, hgood⟩ := hv4 DL hDL
  have hfun : ∀ x, (kummerMonomial n (-c0) • DL) x = (∏ i, n i ^ c0 i)⁻¹ * DL x := by
    intro x; rw [Derivation.smul_apply, smul_eq_mul, kummerMonomial_neg_eq_inv_prod_zpow]
  have hθ : ∀ x ∈ S, (kummerMonomial n (-c0) • DL) x ∈ S := fun x hx => by rw [hfun]; exact hp x hx
  refine ⟨hθ, fun i => ?_, ?_⟩
  · obtain ⟨c, hc, he⟩ := hlog i
    exact ⟨c, hc, by rw [hfun]; exact he⟩
  · have : IsLocalRing S := hreg.toIsLocalRing
    show NotInvariantOrNonnilpotentOnCotangent (maximalIdeal S) (restrictDerivationToSubalgebra S (kummerMonomial n (-c0) • DL) hθ)
    rw [← isLogCanonicalAt_iff_notInvariantOrNonnilpotentOnCotangent S (fun x => (∏ i, n i ^ c0 i)⁻¹ * DL x) _ (fun z => by
      rw [restrictDerivationToSubalgebra_apply, hfun])]
    exact hgood

end Foliation.Curves.LocalToGlobal

import Foliation.Curves.LocalToGlobal.NormalizationState
import Foliation.Curves.LocalToGlobal.KummerNormalizationStatement
import Foliation.Curves.LocalToGlobal.NormalizationFromRingPackage
import Foliation.Curves.LocalToGlobal.KummerTransport
import Foliation.Curves.LocalToGlobal.GradedRingTransport
import Foliation.Curves.LocalToGlobal.GradedNormalizationAssembly
import Foliation.Curves.LocalToGlobal.GoodDerivationEtale
import Foliation.Algebra.DerivationAlgebraicExtension

universe u

namespace Foliation.Curves.LocalToGlobal

open IsLocalRing LocalToGlobal Statement.CompleteModels GlobalStep

def ExistsPostGluingState : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K), D ≠ 0 →
    ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K), IsCompleteModel k AX → IsSmoothModel k AX →
    ∀ W : Desingularization.LogRegularModels.Model k K, IsPrincipalizingBlowupModel D (spaceOfAffineCharts AX) W →
    ∀ (hW : Desingularization.LogRegularModels.IsNormalVariety W) (β : Desingularization.LogRegularModels.IdealSheaf k K) (hβ : Desingularization.LogRegularModels.IsCoherentIdeal W β),
      Desingularization.LogRegularModels.IsCosupportedIn W β (Desingularization.LogRegularModels.pullback (spaceOfAffineCharts AX) (nonGoodLocusIdeal D (spaceOfAffineCharts AX))) →
    ∀ w ∈ (GradedVarietyWithBoundary.ofVariety W hW β hβ).normalizedTubePoints, IsVeryGood D (spaceOfAffineCharts AX) W w.R →
    ∀ (A₀ : Subalgebra k K) (fπ l : K),
      Desingularization.LogRegularModels.IsAffineChart A₀ → Desingularization.LogRegularModels.spec A₀ ⊆ W → (∃ R ∈ Desingularization.LogRegularModels.spec A₀, w.HasCenter R) →
      w.R ∈ Desingularization.LogRegularModels.spec A₀ → fπ ∈ A₀ → fπ ≠ 0 →
      (∀ R ∈ Desingularization.LogRegularModels.spec A₀, Desingularization.LogRegularModels.pullback (spaceOfAffineCharts AX) (nonGoodLocusIdeal D (spaceOfAffineCharts AX)) R = Desingularization.LogRegularModels.spanIn R {fπ}) →
      (∀ R ∈ Desingularization.LogRegularModels.spec A₀, ∀ R₀ ∈ spaceOfAffineCharts AX, Desingularization.LogRegularModels.Dominates R R₀ → IsLocalGeneratorAt k D R₀ l) →
      ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Algebra k L) (_ : IsScalarTower k K L),
        Nonempty (KummerCoverData k K w.R D l fπ L)

theorem prod_eq_prod_castLE_of_eq_one {M : Type*} [CommMonoid M] {e r : ℕ} (hr : r ≤ e) (F : Fin e → M)
    (hF : ∀ i : Fin e, r ≤ (i : ℕ) → F i = 1) : ∏ i, F i = ∏ i : Fin r, F (Fin.castLE hr i) := by
  classical
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin e => (i : ℕ) < r)]
  have h2 : ∏ i : {i : Fin e // ¬ (i : ℕ) < r}, F i = 1 :=
    Finset.prod_eq_one fun i _ => hF i (not_lt.mp i.2)
  rw [h2, mul_one]
  let eqv : Fin r ≃ {i : Fin e // (i : ℕ) < r} :=
    { toFun := fun i => ⟨Fin.castLE hr i, i.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun i => Fin.ext rfl
      right_inv := fun x => Subtype.ext (Fin.ext rfl) }
  exact (Fintype.prod_equiv eqv _ _ (fun i => rfl)).symm

theorem isAlgebraic_of_adjoin_roots {K L : Type*} [Field K] [Field L] [Algebra K L] {r m : ℕ} (hm : 1 ≤ m)
    (n : Fin r → L) (ζ : L) (hζ : ζ ^ m = 1) (hn : ∀ i, ∃ g : K, n i ^ m = algebraMap K L g)
    (hgen : IntermediateField.adjoin K (insert ζ (Set.range n)) = ⊤) : Algebra.IsAlgebraic K L := by
  have hint : ∀ x ∈ insert ζ (Set.range n), IsIntegral K x := by
    rintro x (rfl | ⟨i, rfl⟩)
    · refine IsIntegral.of_pow (by omega : 0 < m) ?_
      rw [hζ]; exact isIntegral_one
    · obtain ⟨g, hg⟩ := hn i
      refine IsIntegral.of_pow (by omega : 0 < m) ?_
      rw [hg]; exact isIntegral_algebraMap
  have h1 : Algebra.IsAlgebraic K (IntermediateField.adjoin K (insert ζ (Set.range n))) :=
    IntermediateField.isAlgebraic_adjoin hint
  refine ⟨fun x => ?_⟩
  have hx : x ∈ IntermediateField.adjoin K (insert ζ (Set.range n)) := by rw [hgen]; trivial
  have := h1.isAlgebraic (⟨x, hx⟩ : IntermediateField.adjoin K (insert ζ (Set.range n)))
  exact (isAlgebraic_algHom_iff (IntermediateField.adjoin K (insert ζ (Set.range n))).val
    Subtype.val_injective).mpr this

theorem derivation_eq_of_algHom_of_isAlgebraic {k K L E : Type*} [Field k] [Field K] [Field L] [Field E] [Algebra k K] [Algebra K L]
    [Algebra k L] [IsScalarTower k K L] [Algebra K E] [Algebra k E] [IsScalarTower k K E] [CharZero K]
    [Algebra.IsAlgebraic K L] (j : L →ₐ[K] E) (DL : Derivation k L L) (DE : Derivation k E E)
    (hK : ∀ c : K, DE (algebraMap K E c) = j (DL (algebraMap K L c))) (x : L) : DE (j x) = j (DL x) := by
  letI : Algebra L E := j.toRingHom.toAlgebra
  let jk : L →ₐ[k] E := j.restrictScalars k
  let Δ : Derivation k L E :=
    { toFun := fun x => DE (j x) - j (DL x)
      map_add' := fun x y => by simp only [map_add]; ring
      map_smul' := fun c x => by
        simp only [RingHom.id_apply]
        have h1 : j (c • x) = c • j x := map_smul jk c x
        have h2 : j (c • DL x) = c • j (DL x) := map_smul jk c (DL x)
        rw [h1, DE.map_smul, DL.map_smul, h2, smul_sub]
      map_one_eq_zero' := by simp
      leibniz' := fun x y => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
        show DE (j (x * y)) - j (DL (x * y)) = j x * (DE (j y) - j (DL y)) + j y * (DE (j x) - j (DL x))
        rw [map_mul, DE.leibniz, DL.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_add,
          map_mul, map_mul]
        ring }
  have hΔK : ∀ c : K, Δ (algebraMap K L c) = 0 := by
    intro c
    show DE (j (algebraMap K L c)) - j (DL (algebraMap K L c)) = 0
    rw [j.commutes, hK, sub_self]
  have := Algebra.derivation_eq_zero_of_isAlgebraic (E := K) Δ hΔK (Algebra.IsAlgebraic.isAlgebraic x)
  exact sub_eq_zero.mp this

end Foliation.Curves.LocalToGlobal

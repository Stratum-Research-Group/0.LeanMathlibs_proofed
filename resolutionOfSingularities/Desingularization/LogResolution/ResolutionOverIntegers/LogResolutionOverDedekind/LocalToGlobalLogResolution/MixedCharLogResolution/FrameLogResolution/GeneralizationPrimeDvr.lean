import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.DominatingSncModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.StalkGeneralizationCorrespondence
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.DominatingModelGeneralization.DiscreteValuationPoints

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncBoundaryTransfer

theorem mem_of_isDVRSubalgebra_le_of_not_le {k K : Type u} [CommRing k] [Field K] [Algebra k K] {O O' : Subalgebra k K}
    (hO : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra O) (hle : O ≤ O') (hne : ¬ O' ≤ O) (w : K) : w ∈ O' := by
  obtain ⟨hv, hn, -⟩ := hO
  obtain ⟨z, hz', hz⟩ := SetLike.not_le_iff_exists.1 hne
  have hzi : z⁻¹ ∈ O := (hv z).resolve_left hz
  have hz0 : z ≠ 0 := by rintro rfl; exact hz O.zero_mem
  by_contra hw
  have hw0 : w ≠ 0 := by rintro rfl; exact hw O'.zero_mem
  have h1 : ∀ n : ℕ, z ^ n * w⁻¹ ∈ O := by
    intro n
    rcases hv (z ^ n * w⁻¹) with h | h
    · exact h
    · exfalso
      apply hw
      have : w = z ^ n * (z ^ n * w⁻¹)⁻¹ := by field_simp
      rw [this]
      exact O'.mul_mem (O'.pow_mem hz' n) (hle h)
  let f : ℕ →o Submodule O O :=
    ⟨fun n => Ideal.span {(⟨z ^ n * w⁻¹, h1 n⟩ : O)}, monotone_nat_of_le_succ fun n => by
      refine (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton'.2 ⟨⟨z⁻¹, hzi⟩, Subtype.ext ?_⟩)
      show z⁻¹ * (z ^ (n + 1) * w⁻¹) = z ^ n * w⁻¹
      field_simp; ring⟩
  obtain ⟨n, hn'⟩ := monotone_stabilizes_iff_noetherian.2 hn f
  have h2 : (⟨z ^ (n + 1) * w⁻¹, h1 (n + 1)⟩ : O) ∈ Ideal.span {(⟨z ^ n * w⁻¹, h1 n⟩ : O)} := by
    have e : Ideal.span {(⟨z ^ n * w⁻¹, h1 n⟩ : O)} = Ideal.span {(⟨z ^ (n + 1) * w⁻¹, h1 (n + 1)⟩ : O)} :=
      hn' (n + 1) (Nat.le_succ n)
    rw [e]; exact Ideal.subset_span rfl
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h2
  have hc' : (c : K) * (z ^ n * w⁻¹) = z ^ (n + 1) * w⁻¹ := congrArg Subtype.val hc
  have : (c : K) = z := by
    have hne0 : z ^ n * w⁻¹ ≠ 0 := mul_ne_zero (pow_ne_zero _ hz0) (inv_ne_zero hw0)
    apply mul_right_cancel₀ hne0
    rw [hc']; ring
  exact hz (this ▸ c.2)

theorem prod_dvd_of_prime_of_not_dvd {R ι : Type*} [CommRing R] (t : ι → R) (ht : ∀ i, Prime (t i)) (hd : ∀ i j, i ≠ j → ¬ t i ∣ t j)
    (a : R) (ha : ∀ i, t i ∣ a) (s : Finset ι) : ∏ i ∈ s, t i ∣ a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    obtain ⟨c, rfl⟩ := ih
    rw [Finset.prod_insert hj, mul_comm]
    rcases (ht j).dvd_or_dvd (ha j) with h | h
    · obtain ⟨i, hi, hji⟩ := (ht j).exists_mem_finset_dvd h
      exact absurd hji (hd j i (by rintro rfl; exact hj hi))
    · exact mul_dvd_mul_left _ h

theorem prime_and_not_dvd_of_isRegularParameterSystem {R : Type u} [CommRing R] [IsRegularLocalRing R] {n : ℕ} {r : Fin n → R}
    (h : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem R n r) : (∀ l, Prime (r l)) ∧ ∀ i j, i ≠ j → ¬ r i ∣ r j :=
  Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.prime_and_not_dvd_of_isPartOfRegularSystemOfParameters r (isPartOfRegularSystemOfParameters_of_span_eq r h.1 h.2.symm)

theorem generalizationPrime_self_eq_maximalIdeal {X : Scheme.{u}} {x : X} (h : x ⤳ x) : generalizationPrime h = maximalIdeal (X.presheaf.stalk x) := by
  unfold generalizationPrime
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  exact Ideal.comap_id _

theorem generalizationPrime_le_iff_specializes (hK : StalkGeneralizationCorrespondence.{u}) {X : Scheme.{u}} {x y y' : X} (h : y ⤳ x) (h' : y' ⤳ x) :
    generalizationPrime h' ≤ generalizationPrime h ↔ y' ⤳ y := by
  obtain ⟨hMem, hGen, -, -, -⟩ := hK
  let T : Closeds X := ⟨closure {y'}, isClosed_closure⟩
  rw [← hGen X T y' x isGenericPoint_closure h', ← hMem X T x y h]
  exact specializes_iff_mem_closure.symm

theorem genericPoint_not_mem_of_isStrictNormalCrossingsFamilyAt {X : Scheme.{u}} [IsIntegral X] {m : ℕ} {D : Fin m → Closeds X}
    (h : IsStrictNormalCrossingsFamilyAt X D (genericPoint X)) (i : Fin m) : genericPoint X ∉ D i := by
  intro hi
  obtain ⟨hreg, n, r, e, hr, -⟩ := h
  have hp := (prime_and_not_dvd_of_isRegularParameterSystem hr).1 (e ⟨i, hi⟩)
  exact hp.not_isUnit ((isUnit_iff_ne_zero (G₀ := X.functionField)).mpr hp.ne_zero)

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S]

theorem exists_not_mem_point_of_ne_genericPoint (M : FunctionFieldModel S k K) {y : S} (hy : y ≠ genericPoint S) : ∃ w : K, w ∉ M.point y := by
  by_contra hc
  push Not at hc
  apply hy
  apply Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.point_injective M
  exact le_antisymm (point_le_of_specializes M ((genericPoint_spec S).specializes (Set.mem_univ y))) (fun w _ => hc w)

theorem eq_of_isDVRSubalgebra_of_specializes (M : FunctionFieldModel S k K) {y y' : S} (hy : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra (M.point y)) (h : y' ⤳ y)
    (hy' : y' ≠ genericPoint S) : y' = y := by
  obtain ⟨w, hw⟩ := exists_not_mem_point_of_ne_genericPoint M hy'
  apply Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.point_injective M
  refine le_antisymm ?_ (point_le_of_specializes M h)
  by_contra hne
  exact hw (mem_of_isDVRSubalgebra_le_of_not_le hy (point_le_of_specializes M h) hne w)

theorem generalizationPrime_eq_stalkIdeal_of_isPrime (hK : StalkGeneralizationCorrespondence.{u}) (M : FunctionFieldModel S k K) (T : Closeds S) (hT : genericPoint S ∉ T) {x y : S}
    (h : y ⤳ x) (hyT : y ∈ T) (hy : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra (M.point y))
    (hP : (stalkIdeal (Scheme.IdealSheafData.vanishingIdeal T) x).IsPrime) :
    generalizationPrime h = stalkIdeal (Scheme.IdealSheafData.vanishingIdeal T) x := by
  obtain ⟨y', h', e⟩ := hK.2.2.2.1 S x _ hP
  have hy'T : y' ∈ T := (hK.1 S T x y' h').2 e.ge
  have hs : y' ⤳ y := (generalizationPrime_le_iff_specializes hK h h').1 (e ▸ (hK.1 S T x y h).1 hyT)
  obtain rfl := eq_of_isDVRSubalgebra_of_specializes M hy hs (by rintro rfl; exact hT hy'T)
  exact e

theorem isDVRSubalgebra_of_maximalIdeal_isPrincipal (M : FunctionFieldModel S k K) {y : S} (hy : y ≠ genericPoint S)
    (hreg : IsRegularLocalRing (S.presheaf.stalk y)) (hm : (maximalIdeal (S.presheaf.stalk y)).IsPrincipal) :
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra (M.point y) := by
  have hval : ValuationRing (S.presheaf.stalk y) :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (S.presheaf.stalk y)).out 5 2).1 hm
  refine ⟨fun t => ?_, isNoetherianRing_of_ringEquiv _ (AffineCharts.stalkEquivPoint M y), exists_not_mem_point_of_ne_genericPoint M hy⟩
  obtain ⟨w, rfl⟩ := M.bij.2 t
  rcases ValuationRing.isInteger_or_isInteger (S.presheaf.stalk y) w with ⟨r, hr⟩ | ⟨r, hr⟩
  · left; rw [← hr]; exact Algebra.subset_adjoin ⟨r, rfl⟩
  · right; rw [← map_inv₀, ← hr]; exact Algebra.subset_adjoin ⟨r, rfl⟩

theorem exists_specializes_isDVRSubalgebra_mem (hK : StalkGeneralizationCorrespondence.{u}) (M : FunctionFieldModel S k K) (Z : Closeds S) {m : ℕ} (D : Fin m → Closeds S)
    (hgen : genericPoint S ∉ Z) (hD : ∀ x : S, x ∉ Z → IsStrictNormalCrossingsFamilyAt S D x) {x : S} (hxZ : x ∉ Z) (i : Fin m)
    (hP : (stalkIdeal (Scheme.IdealSheafData.vanishingIdeal (D i)) x).IsPrime) :
    ∃ y, y ⤳ x ∧ y ∈ D i ∧ y ∉ Z ∧ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra (M.point y) := by
  obtain ⟨y, h, e⟩ := hK.2.2.2.1 S x _ hP
  have hyD : y ∈ D i := (hK.1 S _ x y h).2 e.ge
  have hyZ : y ∉ Z := fun hy => hxZ (h.mem_closed Z.2 hy)
  refine ⟨y, h, hyD, hyZ, ?_⟩
  obtain ⟨hreg, n, r, f, hr, hI⟩ := hD y hyZ
  have hp := (prime_and_not_dvd_of_isRegularParameterSystem hr).1 (f ⟨i, hyD⟩)
  obtain ⟨y', h', e'⟩ := hK.2.2.2.1 S y _ ((Ideal.span_singleton_prime hp.ne_zero).2 hp)
  have hy'D : y' ∈ D i := (hK.1 S _ y y' h').2 (by rw [e']; exact (hI ⟨i, hyD⟩).le)
  have h1 : generalizationPrime (h'.trans h) = generalizationPrime h :=
    le_antisymm ((generalizationPrime_le_iff_specializes hK h _).2 h') (e ▸ (hK.1 S _ x y' (h'.trans h)).1 hy'D)
  obtain rfl := hK.2.2.2.2 S x y' y _ _ h1
  refine isDVRSubalgebra_of_maximalIdeal_isPrincipal M (by rintro rfl; exact genericPoint_not_mem_of_isStrictNormalCrossingsFamilyAt (hD _ hgen) i hyD) hreg ?_
  rw [← generalizationPrime_self_eq_maximalIdeal h', e']
  exact ⟨⟨_, rfl⟩⟩

theorem stalkToField_mem_nonUnitsIn_iff [FaithfulSMul k K] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (M : FunctionFieldModel S k K) {x y : S} (h : y ⤳ x) (a : S.presheaf.stalk x) :
    AffineCharts.stalkToField M x a ∈ nonUnitsIn (M.point y) ↔ a ∈ generalizationPrime h := by
  have e : AffineCharts.stalkToField M x a = AffineCharts.stalkToField M y ((S.presheaf.stalkSpecializes h).hom a) := by
    show M.φ ((stalkToFunctionField x).hom a) = M.φ ((stalkToFunctionField y).hom _)
    rw [← CommRingCat.comp_apply, stalkToFunctionField, stalkToFunctionField, TopCat.Presheaf.stalkSpecializes_comp]
  rw [e, generalizationPrime, Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff, ← AffineCharts.isUnitIn_point_stalkToField_iff M hB y]
  exact ⟨fun h => h.2, fun h => ⟨(AffineCharts.mem_point M).2 ⟨_, rfl⟩, h⟩⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.DominatingModelGeneralization.DiscreteValuationPoints

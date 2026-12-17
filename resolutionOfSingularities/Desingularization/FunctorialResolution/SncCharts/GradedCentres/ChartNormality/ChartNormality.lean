import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.MultiProjection
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentre
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousElements
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousSubideal.HomogeneousSubidealPrime
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
namespace Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartNormality.ChartNormality
open IsLocalRing AddMonoidAlgebra Polynomial

universe u

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

section

noncomputable def _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartNormality.colonIdeal (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) : Ideal S where
  carrier := {a | (a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * x ∈ S}
  add_mem' {a b} ha hb := by
    show ((a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) + (b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) * x ∈ S
    rw [add_mul]; exact S.add_mem ha hb
  zero_mem' := by
    show (0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * x ∈ S
    rw [zero_mul]; exact S.zero_mem
  smul_mem' c a ha := by
    show ((c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) * x ∈ S
    rw [mul_assoc]; exact S.mul_mem c.2 ha

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartNormality.mem_colonIdeal (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (a : S) :
    a ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartNormality.colonIdeal S x ↔ (a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * x ∈ S := Iff.rfl

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartNormality.isHomogeneousIdeal_colonIdeal (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hS : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra S) (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (w : Fin r → ℤ)
    (hx : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree x w) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal S (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartNormality.colonIdeal S x) := by
  intro f hf n _
  show single n ((f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff n) * x ∈ S
  have e : single n ((f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff n) * x = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component ((f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * x) (n + w) := by
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_mul_homogeneous _ x w hx, add_sub_cancel_right]; rfl
  rw [e]; exact hS _ hf (n + w)

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartNormality.single_mul_monomialInverse (c : K) (hc : c ≠ 0) (n : Fin r → ℤ) :
    (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n = 1 := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse
  rw [single_mul_single, add_neg_cancel, mul_inv_cancel₀ hc]
  rfl

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartNormality.exists_pow_mul_mem_of_mem_centreBlowupChart (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (s : ℕ) (c : K) (n : Fin r → ℤ) (hc : c ≠ 0)
    (hg : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) :
    ∀ y ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R π s c n, ∃ N : ℕ, ∀ M, N ≤ M → (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ M * y ∈ R := by
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨z, _, rfl⟩
    · exact ⟨0, fun M _ => R.mul_mem (R.pow_mem hg M) hx⟩
    · refine ⟨1, fun M hM => ?_⟩
      obtain ⟨M', rfl⟩ := Nat.exists_eq_add_of_le hM
      have e : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ (1 + M') * ((z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) =
          ((single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) * ((single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ M' * z) := by ring
      rw [e, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartNormality.single_mul_monomialInverse c hc n, one_mul]
      exact R.mul_mem (R.pow_mem hg _) z.2
  | algebraMap a => exact ⟨0, fun M _ => R.mul_mem (R.pow_mem hg M) (R.algebraMap_mem a)⟩
  | add x y _ _ hx hy =>
    obtain ⟨N1, h1⟩ := hx
    obtain ⟨N2, h2⟩ := hy
    exact ⟨max N1 N2, fun M hM => by
      rw [mul_add]
      exact R.add_mem (h1 M (le_of_max_le_left hM)) (h2 M (le_of_max_le_right hM))⟩
  | mul x y _ _ hx hy =>
    obtain ⟨N1, h1⟩ := hx
    obtain ⟨N2, h2⟩ := hy
    refine ⟨N1 + N2, fun M hM => ?_⟩
    obtain ⟨M', rfl⟩ := Nat.exists_eq_add_of_le hM
    have e : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ (N1 + N2 + M') * (x * y) =
        ((single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ (N1 + M') * x) * ((single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N2 * y) := by ring
    rw [e]
    exact R.mul_mem (h1 _ (Nat.le_add_right _ _)) (h2 _ le_rfl)

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartNormality.exists_pow_mul_mem_of_isIntegral (R S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hRS : R ≤ S) (g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (hgR : g ∈ R)
    (hloc : ∀ y ∈ S, ∃ N : ℕ, ∀ M, N ≤ M → g ^ M * y ∈ R) (hic : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.integralClosureInLaurent R ≤ R)
    {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : IsIntegral S x) : ∃ N : ℕ, g ^ N * x ∈ R := by
  classical
  obtain ⟨p, hpm, hp⟩ := hx
  have hN : ∀ T : Finset ℕ, ∃ N : ℕ, ∀ i ∈ T, ∀ M, N ≤ M → g ^ M * (p.coeff i : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨0, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert a T _ ih =>
      obtain ⟨N1, h1⟩ := ih
      obtain ⟨N2, h2⟩ := hloc _ (p.coeff a).2
      refine ⟨max N1 N2, fun i hi M hM => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact h2 M (le_of_max_le_right hM)
      · exact h1 i hi M (le_of_max_le_left hM)
  obtain ⟨N, hNi⟩ := hN (Finset.range (p.natDegree + 1))
  refine ⟨N, hic ?_⟩
  let G : S := ⟨g ^ N, S.pow_mem (hRS hgR) N⟩
  have hran : ∀ y : S, (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R → y ∈ Set.range (Subalgebra.inclusion hRS) :=
    fun y hy => ⟨⟨y, hy⟩, rfl⟩
  have hq : scaleRoots p G ∈ Polynomial.lifts (Subalgebra.inclusion hRS : R →ₐ[k] S).toRingHom := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [coeff_scaleRoots]
    apply hran
    show (p.coeff i : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (g ^ N) ^ (p.natDegree - i) ∈ R
    rcases lt_trichotomy i p.natDegree with hi | hi | hi
    · obtain ⟨j, hj⟩ : ∃ j, p.natDegree - i = j + 1 := ⟨p.natDegree - i - 1, by omega⟩
      rw [hj, pow_succ]
      have e : (p.coeff i : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * ((g ^ N) ^ j * g ^ N) = (g ^ N * (p.coeff i : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) * (g ^ N) ^ j := by ring
      rw [e]
      exact R.mul_mem (hNi i (Finset.mem_range.2 (by omega)) N le_rfl) (R.pow_mem (R.pow_mem hgR N) j)
    · subst hi
      rw [hpm.coeff_natDegree, Nat.sub_self, pow_zero, mul_one]
      exact R.one_mem
    · rw [coeff_eq_zero_of_natDegree_lt hi]
      simp
  obtain ⟨q, hqmap, -, hqm⟩ := lifts_and_natDegree_eq_and_monic hq ((monic_scaleRoots_iff G).2 hpm)
  refine ⟨q, hqm, ?_⟩
  have e1 : (algebraMap S (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)).comp (Subalgebra.inclusion hRS : R →ₐ[k] S).toRingHom =
      algebraMap R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := by
    ext y; rfl
  rw [← e1, ← Polynomial.eval₂_map, hqmap]
  have e2 : g ^ N * x = algebraMap S (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) G * x := rfl
  rw [e2, scaleRoots_eval₂_mul, hp, mul_zero]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartNormality.exists_eq_mul_of_eval_scaleRoots (A : Type*) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] {p : A[X]} (hpm : p.Monic)
    {b y : A} (hb : b ≠ 0) (hq : eval y (scaleRoots p b) = 0) : ∃ w, y = b * w := by
  have hinj : Function.Injective (algebraMap A (FractionRing A)) := IsFractionRing.injective A (FractionRing A)
  have hb0 : algebraMap A (FractionRing A) b ≠ 0 :=
    fun h => hb (hinj (h.trans (map_zero (algebraMap A (FractionRing A))).symm))
  have hbz : algebraMap A (FractionRing A) b * (algebraMap A (FractionRing A) y / algebraMap A (FractionRing A) b) =
      algebraMap A (FractionRing A) y := by
    field_simp
  have hz : eval₂ (algebraMap A (FractionRing A))
      (algebraMap A (FractionRing A) y / algebraMap A (FractionRing A) b) p = 0 := by
    have e : algebraMap A (FractionRing A) b ^ p.natDegree * eval₂ (algebraMap A (FractionRing A))
        (algebraMap A (FractionRing A) y / algebraMap A (FractionRing A) b) p = 0 := by
      rw [← scaleRoots_eval₂_mul, hbz, Polynomial.eval₂_at_apply, hq, map_zero]
    exact (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ hb0)
  have hzi : IsIntegral A (algebraMap A (FractionRing A) y / algebraMap A (FractionRing A) b) := ⟨p, hpm, hz⟩
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1 hzi
  refine ⟨w, hinj ?_⟩
  rw [map_mul, hw, hbz]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartNormality.mem_of_homogeneous_integral (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hS : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra S)
    (hreg : ∀ (P : Ideal S) [P.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal S P → IsRegularLocalRing (Localization.AtPrime P))
    {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} {w : Fin r → ℤ} (hxw : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree x w) (hx : IsIntegral S x)
    (b : S) (hb : (b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ≠ 0) (hbx : (b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * x ∈ S) : x ∈ S := by
  by_contra hxS
  have hne : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartNormality.colonIdeal S x ≠ ⊤ := by
    intro h
    have h1 : (1 : S) ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartNormality.colonIdeal S x := h ▸ Submodule.mem_top
    apply hxS
    have h2 : ((1 : S) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * x ∈ S := (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartNormality.mem_colonIdeal S x 1).1 h1
    rw [Subalgebra.coe_one, one_mul] at h2
    exact h2
  have hP := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.exists_homogeneous_prime_le S hS (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartNormality.isHomogeneousIdeal_colonIdeal S hS x w hxw) hne
  refine hP.elim fun P hP => ?_
  have := hP.1
  have := hreg P hP.2.1
  have : IsIntegrallyClosed (Localization.AtPrime P) := _root_.Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing _
  have hinjSA : Function.Injective (algebraMap S (Localization.AtPrime P)) :=
    IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors
  have hx' := hx
  refine hx'.elim fun p hp => ?_
  have hpm : p.Monic := hp.1
  have hq : eval (⟨(b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * x, hbx⟩ : S) (scaleRoots p b) = 0 := by
    apply Subtype.val_injective
    have h2 : ((eval (⟨(b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * x, hbx⟩ : S) (scaleRoots p b) : S) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) =
        eval₂ (algebraMap S (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (algebraMap S (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) b * x) (scaleRoots p b) :=
      (Polynomial.eval₂_at_apply (algebraMap S (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (⟨(b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * x, hbx⟩ : S)).symm
    rw [h2, scaleRoots_eval₂_mul, hp.2, mul_zero]
    rfl
  have hb0 : algebraMap S (Localization.AtPrime P) b ≠ 0 := fun h =>
    hb (congrArg Subtype.val (hinjSA (h.trans (map_zero (algebraMap S (Localization.AtPrime P))).symm)))
  have hq' : eval (algebraMap S (Localization.AtPrime P) ⟨(b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * x, hbx⟩)
      (scaleRoots (p.map (algebraMap S (Localization.AtPrime P))) (algebraMap S (Localization.AtPrime P) b)) = 0 := by
    rw [← map_scaleRoots p b _ (by rw [hpm.leadingCoeff, map_one]; exact one_ne_zero), eval_map,
      eval₂_at_apply, hq, map_zero]
  have hdvd := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartNormality.exists_eq_mul_of_eval_scaleRoots (Localization.AtPrime P) (hpm.map _) hb0 hq'
  refine hdvd.elim fun v hv => ?_
  have hsurj := IsLocalization.mk'_surjective P.primeCompl v
  refine hsurj.elim fun at' hat => ?_
  have hspec : IsLocalization.mk' (Localization.AtPrime P) at'.1 at'.2 *
      algebraMap S (Localization.AtPrime P) at'.2 = algebraMap S (Localization.AtPrime P) at'.1 :=
    IsLocalization.mk'_spec _ _ _
  have e3 : algebraMap S (Localization.AtPrime P) ((⟨(b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * x, hbx⟩ : S) * at'.2) =
      algebraMap S (Localization.AtPrime P) (b * at'.1) := by
    have hat' : IsLocalization.mk' (Localization.AtPrime P) at'.1 at'.2 = v := hat
    rw [map_mul, map_mul, hv, ← hspec, hat']
    ring
  have e4 := congrArg Subtype.val (hinjSA e3)
  have e4' : ((b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * x) * (at'.2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = (b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * at'.1 := e4
  have e5 : (b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * ((at'.2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * x - at'.1) = 0 := by linear_combination e4'
  have e6 : (at'.2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * x = at'.1 := sub_eq_zero.1 ((mul_eq_zero.1 e5).resolve_left hb)
  have ht : (at'.2 : S) ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartNormality.colonIdeal S x := (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartNormality.mem_colonIdeal S x _).2 (e6 ▸ (at'.1).2)
  exact at'.2.2 (hP.2.2 ht)

end

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart_normal_of_lowersBranchCount (h : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.CentreBlowupLowersBranchCount.{u}) : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.CentreBlowupChartPreservesNormality.{u} := by
  intro k _ K _ _ r R _ π t e s hs hgood hnbr c n hc hg hcen hic
  have hst := h k K r R π e s hs hgood hnbr c n hc hg hcen
  refine hst.2.elim fun π' hπ' => ?_
  have hG := hπ'.2.2.1
  have hS : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R π s c n) := hG.1
  have hreg : ∀ (P : Ideal (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R π s c n)) [P.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R π s c n) P →
      IsRegularLocalRing (Localization.AtPrime P) := fun P _ hPh => (hG.2.2.2.2.2 P hPh).1
  intro x hx
  have hxi : IsIntegral (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R π s c n) x := hx
  have hRS : R ≤ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R π s c n := fun y hy => Algebra.subset_adjoin (Or.inl hy)
  obtain ⟨N, hN⟩ := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartNormality.exists_pow_mul_mem_of_isIntegral R _ hRS _ hg (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartNormality.exists_pow_mul_mem_of_mem_centreBlowupChart R π s c n hc hg) hic hxi
  have hgr : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R := hgood.1
  have hgN : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N = single (N • n) (c ^ N) := single_pow _ _ _
  rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.sum_component x]
  refine Subalgebra.sum_mem _ fun m _ => ?_
  refine _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartNormality.mem_of_homogeneous_integral (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R π s c n) hS hreg (w := m) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.homogeneous_component x m) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.isIntegral_component _ hS hxi m)
    ⟨_, Subalgebra.pow_mem _ (hRS hg) N⟩ ?_ ?_
  · show (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N ≠ 0
    rw [hgN]
    intro h0
    apply pow_ne_zero N hc
    have h1 := congrArg (fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r => f.coeff (N • n)) h0
    simpa using h1
  · show (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component m x ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R π s c n
    have e : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component m x = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component ((single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N * x) (m + N • n) := by
      rw [mul_comm ((single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N) x, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_mul_homogeneous x _ (N • n) (hgN ▸ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousSubideal.isHomogeneousOfDegree_single _ _),
        add_sub_cancel_right, mul_comm]
      rfl
    rw [e]
    exact hRS (hgr _ hN (m + N • n))

end

end Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartNormality.ChartNormality

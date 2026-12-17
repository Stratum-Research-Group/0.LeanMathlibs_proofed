import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.WeakFactorization.StratumCharts.Faces
import Desingularization.WeakFactorization.CoordinateIdeals.HomogeneousInVariables
import Desingularization.WeakFactorization.CoordinateIdeals.KillingVariables
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.StratumCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs Desingularization.WeakFactorization.BarycentricBlowups

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def chartAlgebra (R : Subalgebra k K) {r : ℕ} (e : Fin r → Kˣ) (T : Finset (Fin r)) (j : Fin r) : Subalgebra k K :=
  Algebra.adjoin k ((R : Set K) ∪ (fun t => (e t : K) / e j) '' (T : Set (Fin r)))

def chartFaceSet (R : Subalgebra k K) {r : ℕ} (e : Fin r → Kˣ) (T : Finset (Fin r)) (j : Fin r) (S T₁ : Finset (Fin r)) :
    Set K :=
  _root_.Desingularization.LogRegularModels.spanIn (chartAlgebra R e T j) ((fun i => (e i : K)) '' (S : Set (Fin r)) ∪ (fun i => (e i : K) / e j) '' (T₁ : Set (Fin r)))

theorem le_chartAlgebra (R : Subalgebra k K) {r : ℕ} (e : Fin r → Kˣ) (T : Finset (Fin r)) (j : Fin r) : R ≤ chartAlgebra R e T j := by
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem coord_ratio_mem_chartAlgebra (R : Subalgebra k K) {r : ℕ} (e : Fin r → Kˣ) {T : Finset (Fin r)} (j : Fin r) {t : Fin r}
    (ht : t ∈ T) : (e t : K) / e j ∈ chartAlgebra R e T j := by
  exact Algebra.subset_adjoin (Or.inr ⟨t, ht, rfl⟩)

theorem exists_unit_mul_mem_spanIn (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {A ρ : Subalgebra k K} (hρ : ρ ∈ _root_.Desingularization.LogRegularModels.spec A) {G : Set K} {y : K} (hy : y ∈ _root_.Desingularization.LogRegularModels.spanIn ρ G) :
    ∃ s ∈ A, _root_.Desingularization.LogRegularModels.IsUnitIn ρ s ∧ s * y ∈ _root_.Desingularization.LogRegularModels.spanIn A G := by
  obtain ⟨-, hloc⟩ := hB.spec_iff.1 hρ
  exact (hB.span_loc hloc).1 hy

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (F : BirationalAlgebraFacts k) {K : Type u} [Field K] [Algebra k K]
include F

theorem chartFaceSet_prime_and_le_span {R : Subalgebra k K} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R) {πR : Set K} (Cd : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (hCd : Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord Cd)
    (T : Finset (Fin Cd.r)) {j : Fin Cd.r} (hjT : j ∈ T) (S T₁ : Finset (Fin Cd.r)) (hTS : T ⊆ S)
    (hT₁ : T₁ ⊆ T.erase j) :
    (∀ x ∈ chartAlgebra R Cd.e T j, ∀ y ∈ chartAlgebra R Cd.e T j, x * y ∈ chartFaceSet R Cd.e T j S T₁ →
      x ∈ chartFaceSet R Cd.e T j S T₁ ∨ y ∈ chartFaceSet R Cd.e T j S T₁) ∧
    (∀ x ∈ R, x ∈ chartFaceSet R Cd.e T j S T₁ → x ∈ _root_.Desingularization.LogRegularModels.spanIn R ((fun i => (Cd.e i : K)) '' (S : Set (Fin Cd.r)))) := by
  classical
  have hB := F.subalgebra_spectrum
  have hS := F.snc_log_coordinates
  have hEFT : Desingularization.SemistableReduction.SingularLocusIdeals.IsEssentiallyFiniteType R := by
    obtain ⟨A, hA, hRA⟩ := hR
    exact ⟨A, hA.1, hA.2.1, hRA⟩
  have hmem := hS.mem Cd hEFT hCd
  have heR : ∀ i, (Cd.e i : K) ∈ R := fun i => (hmem.1 i).1
  let z : Fin Cd.r → R := fun i => ⟨(Cd.e i : K), heR i⟩
  have hspan : ∀ (A' : Set (Fin Cd.r)) (x : R), x ∈ Ideal.span (z '' A') ↔
      (x : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R ((fun i => (Cd.e i : K)) '' A') := by
    intro A' x
    have himg : (fun i => (Cd.e i : K)) '' A' = (Algebra.linearMap R K) '' (z '' A') := by
      rw [Set.image_image]; rfl
    unfold _root_.Desingularization.LogRegularModels.spanIn
    rw [SetLike.mem_coe, himg, Submodule.span_image, Submodule.mem_map]
    constructor
    · intro hx; exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      have hyx' : y = x := Subtype.ext hyx
      rw [← hyx']; exact hy
  have hface : ∀ A' : Finset (Fin Cd.r), (Ideal.span (z '' (A' : Set (Fin Cd.r)))).IsPrime ∧
      ∀ i ∉ A', z i ∉ Ideal.span (z '' (A' : Set (Fin Cd.r))) := by
    intro A'
    obtain ⟨ξ, hξ, hcl, hunit, -, -⟩ := hS.face Cd hEFT hCd A' ∅
    have hRξ : R ≤ ξ := ((hB.spec_iff).1 hξ).2.1
    have hcl' : Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ R =
        _root_.Desingularization.LogRegularModels.spanIn R ((fun i => (Cd.e i : K)) '' (A' : Set (Fin Cd.r))) := by
      rw [hcl]; simp
    have hiff : ∀ x : R, x ∈ Ideal.span (z '' (A' : Set (Fin Cd.r))) ↔
        ¬ _root_.Desingularization.LogRegularModels.IsUnitIn ξ (x : K) := by
      intro x
      rw [hspan, ← hcl']
      unfold Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal
        _root_.Desingularization.LogRegularModels.nonUnits
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨-, h⟩; exact (h hRξ).2
      · intro h; exact ⟨x.2, fun _ => ⟨hRξ x.2, h⟩⟩
    refine ⟨Ideal.isPrime_iff.2 ⟨?_, ?_⟩, ?_⟩
    · intro htop
      have h1 : (1 : R) ∈ Ideal.span (z '' (A' : Set (Fin Cd.r))) := htop ▸ Submodule.mem_top
      exact (hiff 1).1 h1 (by refine ⟨?_, ?_, ?_⟩ <;> simp)
    · intro a b hab
      rw [hiff] at hab
      rw [hiff, hiff]
      by_contra hcon
      push Not at hcon
      apply hab
      obtain ⟨ha, hb⟩ := hcon
      refine ⟨?_, ?_, ?_⟩
      · simpa using ξ.mul_mem ha.1 hb.1
      · simpa using mul_ne_zero ha.2.1 hb.2.1
      · simpa [mul_inv] using ξ.mul_mem hb.2.2 ha.2.2
    · intro i hi hmem'
      exact (hiff (z i)).1 hmem' (hunit i hi)
  have hkey0 : ∀ (T' : Finset (Fin Cd.r)) (N : ℕ) (G : MvPolynomial (Fin Cd.r) R),
      G.IsHomogeneous N → (∀ β ∈ G.support, ∀ i ∉ T', β i = 0) →
      MvPolynomial.eval z G = 0 → ∀ β, MvPolynomial.coeff β G ∈ Ideal.span (z '' (T' : Set (Fin Cd.r))) := by
    intro T' N G hG hsupp h0 β
    exact Desingularization.WeakFactorization.CoordinateIdeals.coeff_mem_of_eval_eq_zero_of_prime z
      (fun S' => (hface S').1) (fun S' i hi => (hface S').2 i hi) T' N G
      ⟨fun β hβ => by rw [Finsupp.degree_eq_weight_one]; exact hG hβ,
       fun β hβ => hsupp β (MvPolynomial.mem_support_iff.2 hβ)⟩ h0 β
  set τ : Fin Cd.r → K := fun i => (Cd.e i : K) / (Cd.e j : K) with hτ
  set supp := MvPolynomial.supported R ((T.erase j : Finset (Fin Cd.r)) : Set (Fin Cd.r)) with hsuppdef
  have hkey : ∀ f : MvPolynomial (Fin Cd.r) R, f ∈ supp →
      MvPolynomial.aeval τ f = 0 → ∀ β, MvPolynomial.coeff β f ∈ Ideal.span (z '' (T : Set (Fin Cd.r))) := by
    intro f hf h0
    refine Desingularization.WeakFactorization.CoordinateIdeals.chart_coefficient_key (B := K) z T j hjT τ
      ?_ (fun a b h => Subtype.ext h) (hkey0 T) f ?_ h0
    · intro t _
      show (Cd.e t : K) = (Cd.e j : K) * ((Cd.e t : K) / (Cd.e j : K))
      have := (Cd.e j).ne_zero
      field_simp
    · intro γ hγ i hi
      by_contra hne
      have hv : i ∈ f.vars := (MvPolynomial.mem_vars_iff_mem_support i).2 ⟨γ, hγ, Finsupp.mem_support_iff.2 hne⟩
      exact hi (MvPolynomial.mem_supported.1 hf hv)
  set P := Ideal.span (z '' (S : Set (Fin Cd.r))) with hPdef
  haveI hPprime : P.IsPrime := (hface S).1
  have hTS' : Ideal.span (z '' (T : Set (Fin Cd.r))) ≤ P :=
    Ideal.span_mono (Set.image_mono (Finset.coe_subset.2 hTS))
  set Wv := (T.erase j) \ T₁ with hWv
  set π : MvPolynomial (Fin Cd.r) R →+* MvPolynomial (Fin Cd.r) (R ⧸ P) :=
    (MvPolynomial.map (Ideal.Quotient.mk P)).comp
      (Desingularization.WeakFactorization.CoordinateIdeals.killVariables Wv).toRingHom with hπ
  have hπ0 : ∀ f, (∀ β, MvPolynomial.coeff β f ∈ P) → π f = 0 := by
    intro f hf
    ext β
    simp only [hπ, RingHom.comp_apply, AlgHom.coe_toRingHom, MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply]
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change MvPolynomial.coeff β (Desingularization.WeakFactorization.CoordinateIdeals.killVariables Wv f) ∈ P
    by_cases hβ : ∀ i ∉ Wv, β i = 0
    · rw [Desingularization.WeakFactorization.CoordinateIdeals.coeff_killVariables_of hβ]; exact hf β
    · rw [Desingularization.WeakFactorization.CoordinateIdeals.coeff_killVariables_of_not hβ]; exact P.zero_mem
  have hWD : ∀ f g, f ∈ supp → g ∈ supp → MvPolynomial.aeval τ f = MvPolynomial.aeval τ g → π f = π g := by
    intro f g hf hg hfg
    have h := hkey (f - g) (Subalgebra.sub_mem _ hf hg) (by rw [map_sub, hfg, sub_self])
    rw [← sub_eq_zero, ← map_sub]
    exact hπ0 _ (fun β => hTS' (h β))
  have hrep : ∀ b ∈ chartAlgebra R Cd.e T j, ∃ f ∈ supp, MvPolynomial.aeval τ f = b := by
    intro b hb
    have hle : chartAlgebra R Cd.e T j ≤ (supp.map (MvPolynomial.aeval τ)).restrictScalars k := by
      unfold chartAlgebra
      rw [Algebra.adjoin_le_iff]
      rintro x (hx | ⟨t, ht, rfl⟩)
      · rw [SetLike.mem_coe, Subalgebra.mem_restrictScalars, Subalgebra.mem_map]
        exact ⟨algebraMap R (MvPolynomial (Fin Cd.r) R) ⟨x, hx⟩, supp.algebraMap_mem _,
          (MvPolynomial.aeval τ).commutes _⟩
      · rw [SetLike.mem_coe, Subalgebra.mem_restrictScalars, Subalgebra.mem_map]
        by_cases htj : t = j
        · refine ⟨1, Subalgebra.one_mem _, ?_⟩
          show MvPolynomial.aeval τ 1 = (Cd.e t : K) / (Cd.e j : K)
          rw [map_one, htj, div_self (Units.ne_zero _)]
        · refine ⟨MvPolynomial.X t, ?_, MvPolynomial.aeval_X τ t⟩
          exact MvPolynomial.X_mem_supported.2 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨htj, ht⟩))
    have h1 := hle hb
    rw [Subalgebra.mem_restrictScalars, Subalgebra.mem_map] at h1
    exact h1
  have hτB : ∀ i ∈ T, τ i ∈ chartAlgebra R Cd.e T j := fun i hi => coord_ratio_mem_chartAlgebra R Cd.e j hi
  have hsub : ∀ x ∈ Submodule.span R ((fun i => (Cd.e i : K)) '' (S : Set (Fin Cd.r))),
      x ∈ Submodule.span (chartAlgebra R Cd.e T j)
        ((fun i => (Cd.e i : K)) '' (S : Set (Fin Cd.r)) ∪ (fun i => (Cd.e i : K) / Cd.e j) '' (T₁ : Set (Fin Cd.r))) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (Or.inl hx)
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      have h : a • x = (⟨(a : K), le_chartAlgebra R Cd.e T j a.2⟩ : chartAlgebra R Cd.e T j) • x := rfl
      rw [h]; exact Submodule.smul_mem _ _ hx
  have hchar : ∀ f ∈ supp, π f = 0 → MvPolynomial.aeval τ f ∈ chartFaceSet R Cd.e T j S T₁ := by
    intro f hf hπf
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    unfold chartFaceSet _root_.Desingularization.LogRegularModels.spanIn
    rw [SetLike.mem_coe]
    refine Submodule.sum_mem _ (fun d hd => ?_)
    have hdT : ∀ i ∈ d.support, i ∈ T.erase j := fun i hi =>
      MvPolynomial.mem_supported.1 hf ((MvPolynomial.mem_vars_iff_mem_support i).2 ⟨d, hd, hi⟩)
    have hcB : algebraMap R K (MvPolynomial.coeff d f) ∈ chartAlgebra R Cd.e T j :=
      le_chartAlgebra R Cd.e T j (MvPolynomial.coeff d f).2
    have hprodB : ∀ s ⊆ d.support, (∏ i ∈ s, τ i ^ d i) ∈ chartAlgebra R Cd.e T j := fun s hs =>
      prod_mem (fun i hi => pow_mem (hτB i (Finset.mem_of_mem_erase (hdT i (hs hi)))) _)
    by_cases hW : ∀ i ∉ Wv, d i = 0
    · have hc : MvPolynomial.coeff d f ∈ P := by
        have h1 := congrArg (MvPolynomial.coeff d) hπf
        simp only [hπ, RingHom.comp_apply, MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply] at h1
        change Ideal.Quotient.mk P (MvPolynomial.coeff d
          (Desingularization.WeakFactorization.CoordinateIdeals.killVariables Wv f)) = 0 at h1
        rw [Desingularization.WeakFactorization.CoordinateIdeals.coeff_killVariables_of hW] at h1
        exact Ideal.Quotient.eq_zero_iff_mem.1 h1
      have hcK := hsub _ ((hspan (S : Set (Fin Cd.r)) _).1 hc)
      have he : algebraMap R K (MvPolynomial.coeff d f) * ∏ i ∈ d.support, τ i ^ d i =
          (⟨∏ i ∈ d.support, τ i ^ d i, hprodB _ subset_rfl⟩ : chartAlgebra R Cd.e T j) •
            ((MvPolynomial.coeff d f : R) : K) := by
        change _ = (∏ i ∈ d.support, τ i ^ d i) * ((MvPolynomial.coeff d f : R) : K)
        rw [mul_comm]; rfl
      rw [he]; exact Submodule.smul_mem _ _ hcK
    · push Not at hW
      obtain ⟨t, htW, hdt⟩ := hW
      have htd : t ∈ d.support := Finsupp.mem_support_iff.2 hdt
      have htT₁ : t ∈ T₁ := by
        by_contra h; exact htW (Finset.mem_sdiff.2 ⟨hdT t htd, h⟩)
      rw [← Finset.mul_prod_erase d.support (fun i => τ i ^ d i) htd]
      have hpow : τ t ^ d t = τ t * τ t ^ (d t - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [hpow]
      have hrest : algebraMap R K (MvPolynomial.coeff d f) *
          (τ t ^ (d t - 1) * ∏ i ∈ d.support.erase t, τ i ^ d i) ∈ chartAlgebra R Cd.e T j :=
        mul_mem hcB (mul_mem (pow_mem (hτB t (Finset.mem_of_mem_erase (hdT t htd))) _)
          (hprodB _ (Finset.erase_subset _ _)))
      have he : algebraMap R K (MvPolynomial.coeff d f) *
          (τ t * τ t ^ (d t - 1) * ∏ i ∈ d.support.erase t, τ i ^ d i) =
          (⟨_, hrest⟩ : chartAlgebra R Cd.e T j) • τ t := by
        change _ = (algebraMap R K (MvPolynomial.coeff d f) *
          (τ t ^ (d t - 1) * ∏ i ∈ d.support.erase t, τ i ^ d i)) * τ t
        ring
      rw [he]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨t, htT₁, rfl⟩))
  have hsound : ∀ x ∈ chartFaceSet R Cd.e T j S T₁, ∃ f ∈ supp, MvPolynomial.aeval τ f = x ∧ π f = 0 := by
    intro x hx
    unfold chartFaceSet _root_.Desingularization.LogRegularModels.spanIn at hx
    rw [SetLike.mem_coe] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i, hi, rfl⟩ | ⟨t, ht, rfl⟩
      · refine ⟨algebraMap R (MvPolynomial (Fin Cd.r) R) (z i), supp.algebraMap_mem _,
          (MvPolynomial.aeval τ).commutes _, hπ0 _ (fun β => ?_)⟩
        rw [MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C]
        split_ifs
        · exact Ideal.subset_span ⟨i, hi, rfl⟩
        · exact P.zero_mem
      · have htT : t ∈ T.erase j := hT₁ ht
        refine ⟨MvPolynomial.X t, MvPolynomial.X_mem_supported.2 (Finset.mem_coe.2 htT),
          MvPolynomial.aeval_X τ t, ?_⟩
        have htW : t ∉ Wv := fun h => (Finset.mem_sdiff.1 h).2 ht
        change MvPolynomial.map (Ideal.Quotient.mk P)
          (Desingularization.WeakFactorization.CoordinateIdeals.killVariables Wv (MvPolynomial.X t)) = 0
        rw [Desingularization.WeakFactorization.CoordinateIdeals.killVariables_X, if_neg htW, map_zero]
    | zero => exact ⟨0, supp.zero_mem, map_zero _, map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨f, hf, rfl, hf0⟩ := hx
      obtain ⟨g, hg, rfl, hg0⟩ := hy
      exact ⟨f + g, supp.add_mem hf hg, map_add _ _ _, by rw [map_add, hf0, hg0, add_zero]⟩
    | smul b x _ hx =>
      obtain ⟨f, hf, rfl, hf0⟩ := hx
      obtain ⟨g, hg, hgb⟩ := hrep b b.2
      refine ⟨g * f, supp.mul_mem hg hf, ?_, by rw [map_mul, hf0, mul_zero]⟩
      rw [map_mul, hgb]; rfl
  constructor
  · intro x hx y hy hxy
    obtain ⟨f, hf, rfl⟩ := hrep x hx
    obtain ⟨g, hg, rfl⟩ := hrep y hy
    obtain ⟨h, hh, hhe, hh0⟩ := hsound _ hxy
    have hfg : π (f * g) = 0 := by
      rw [hWD (f * g) h (supp.mul_mem hf hg) hh (by rw [map_mul, hhe])]; exact hh0
    rw [map_mul] at hfg
    rcases mul_eq_zero.1 hfg with h1 | h1
    · exact Or.inl (hchar f hf h1)
    · exact Or.inr (hchar g hg h1)
  · intro x hx hxP
    obtain ⟨h, hh, hhe, hh0⟩ := hsound x hxP
    have hC : π (algebraMap R (MvPolynomial (Fin Cd.r) R) ⟨x, hx⟩) = 0 := by
      rw [hWD _ h (supp.algebraMap_mem _) hh (by rw [hhe]; exact (MvPolynomial.aeval τ).commutes _)]
      exact hh0
    have hxmem : (⟨x, hx⟩ : R) ∈ P := by
      change MvPolynomial.map (Ideal.Quotient.mk P)
        (Desingularization.WeakFactorization.CoordinateIdeals.killVariables Wv
          (algebraMap R (MvPolynomial (Fin Cd.r) R) ⟨x, hx⟩)) = 0 at hC
      rw [AlgHom.commutes, MvPolynomial.algebraMap_eq, MvPolynomial.map_C, MvPolynomial.C_eq_zero,
        Ideal.Quotient.eq_zero_iff_mem] at hC
      exact hC
    exact (hspan (S : Set (Fin Cd.r)) ⟨x, hx⟩).1 hxmem

end
end Desingularization.WeakFactorization.StratumCharts

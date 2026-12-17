import Desingularization.SemistableReduction.LevelModels.StableIdeals.VerticalResolutionIdeal
import Desingularization.SemistableReduction.SeriesFamilies.PresentationChains
import Desingularization.SemistableReduction.SeriesFamilies.BallPresentations
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.SemistableReduction.SncBlowups.StableSncModelDefs
import Desingularization.SemistableReduction.SncBlowups.JacobianCriterionDefs
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals
universe u

noncomputable def logJacobianRowsYW {kk K : Type u} [Field kk] [Field K] [Algebra kk K] {R : Subalgebra kk K} {πR : Set K}
    (C : Desingularization.LogRegularModels.LogCoordinates R πR) (s : PowerSeriesMap K) : (Fin C.c ⊕ Fin C.d) → MvPowerSeries s.σ K :=
  Sum.elim (fun i => s.τ (C.y i)) (fun i => s.τ (C.W i))

def LogSubmersiveRestrictionAtCut (kk : Type u) [Field kk] : Prop :=
  ∀ {K K' : Type u} [Field K] [Algebra kk K] [Field K'] [Algebra kk K'] (π : Desingularization.LogRegularModels.IdealSheaf kk K) (ϖ : K) (ξ R : Subalgebra kk K)
    (ρ : ξ →ₐ[kk] K') (r : ℕ) (t q : LocalPresentation kk K) (t' q' : LocalPresentation kk K'),
    IsEssentiallyFiniteType R → IsPoint R → π R ⊆ R → (∃ f ∈ π R, f ≠ 0) → ξ ∈ Desingularization.LogRegularModels.spec R → R ≤ ξ → IsResidueMap ξ ρ → 0 < r → IsSncCut π ϖ ξ R r →
    Induces ξ ρ t t' → Induces ξ ρ q q' → t.τ ϖ = C ϖ → q.τ ϖ = C ϖ →
    PreservesCoeffs t.τ (R : Set K) → PreservesCoeffs q.τ (R : Set K) → PreservesCoeffs t.τ (closureIdeal ξ R) → PreservesCoeffs q.τ (closureIdeal ξ R) →
    t.T ∈ R → q.T ∈ R → IsPoint (residueImage ρ R) → (∀ f ∈ π R, HasCoeffsIn (Desingularization.LogRegularModels.radical R (π R)) ((composeList [t, q]).τ f)) →
    Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.IsRelativelyLogSubmersive π R ϖ (composeList [t, q]) →
    ∀ π' : Desingularization.LogRegularModels.IdealSheaf kk K', (1 : K') ∈ π' (residueImage ρ R) → IsLogSubmersive π' (residueImage ρ R) (composeList [t', q'])

def ExistsCutCoordUnitMinorYW (kk : Type u) [Field kk] : Prop :=
  ∀ {K : Type u} [Field K] [Algebra kk K] (π : Desingularization.LogRegularModels.IdealSheaf kk K) (ϖ : K) (ξ R : Subalgebra kk K) (r : ℕ) (t q : LocalPresentation kk K),
    IsEssentiallyFiniteType R → IsPoint R → π R ⊆ R → (∃ f ∈ π R, f ≠ 0) → ξ ∈ Desingularization.LogRegularModels.spec R → R ≤ ξ → 0 < r → IsSncCut π ϖ ξ R r →
    t.τ ϖ = C ϖ → q.τ ϖ = C ϖ →
    PreservesCoeffs t.τ (R : Set K) → PreservesCoeffs q.τ (R : Set K) → PreservesCoeffs t.τ (closureIdeal ξ R) → PreservesCoeffs q.τ (closureIdeal ξ R) →
    (∀ f ∈ π R, HasCoeffsIn (Desingularization.LogRegularModels.radical R (π R)) ((composeList [t, q]).τ f)) → Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.IsRelativelyLogSubmersive π R ϖ (composeList [t, q]) →
    ∃ (Cc : Desingularization.LogRegularModels.LogCoordinates R (π R)) (a : (Fin Cc.c ⊕ Fin Cc.d) → (composeList [t, q]).σ), IsSncLogCoord Cc ∧ Cc.r = r ∧
      closureIdeal ξ R = Desingularization.LogRegularModels.spanIn R (Set.range fun i => (Cc.e i : K)) ∧
      Desingularization.LogRegularModels.IsUnitIn R (Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (logJacobianRowsYW Cc (composeList [t, q]) i)))

noncomputable def logJacobianRowsDrop {kk K : Type u} [Field kk] [Field K] [Algebra kk K] {R : Subalgebra kk K} {πR : Set K}
    (C' : Desingularization.LogRegularModels.LogCoordinates R πR) (i₁ : Fin C'.r) (s : PowerSeriesMap K) : ({i : Fin C'.r // i ≠ i₁} ⊕ (Fin C'.c ⊕ Fin C'.d)) → MvPowerSeries s.σ K :=
  Sum.elim (fun i => C ((C'.e i.1 : K)⁻¹) * s.τ (C'.e i.1)) (logJacobianRowsYW C' s)

def ExistsCutCoordUnitMinorDropRow (kk : Type u) [Field kk] : Prop :=
  ∀ {K : Type u} [Field K] [Algebra kk K] (π : Desingularization.LogRegularModels.IdealSheaf kk K) (ϖ : K) (ξ R : Subalgebra kk K) (r : ℕ) (t q : LocalPresentation kk K),
    IsEssentiallyFiniteType R → IsPoint R → π R ⊆ R → (∃ f ∈ π R, f ≠ 0) → ξ ∈ Desingularization.LogRegularModels.spec R → R ≤ ξ → 0 < r → IsSncCut π ϖ ξ R r →
    t.τ ϖ = C ϖ → q.τ ϖ = C ϖ →
    PreservesCoeffs t.τ (R : Set K) → PreservesCoeffs q.τ (R : Set K) → PreservesCoeffs t.τ (closureIdeal ξ R) → PreservesCoeffs q.τ (closureIdeal ξ R) →
    (∀ f ∈ π R, HasCoeffsIn (Desingularization.LogRegularModels.radical R (π R)) ((composeList [t, q]).τ f)) → Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.IsRelativelyLogSubmersive π R ϖ (composeList [t, q]) →
    ∃ (Cc : Desingularization.LogRegularModels.LogCoordinates R (π R)) (i₁ : Fin Cc.r) (a : ({i : Fin Cc.r // i ≠ i₁} ⊕ (Fin Cc.c ⊕ Fin Cc.d)) → (composeList [t, q]).σ),
      IsSncLogCoord Cc ∧ Cc.r = r ∧ closureIdeal ξ R = Desingularization.LogRegularModels.spanIn R (Set.range fun i => (Cc.e i : K)) ∧
      (∀ n, HasCoeffsIn R (logJacobianRowsDrop Cc i₁ (composeList [t, q]) n)) ∧
      Desingularization.LogRegularModels.IsUnitIn R (Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (logJacobianRowsDrop Cc i₁ (composeList [t, q]) i)))

namespace UnitDeterminants
theorem exists_det_submatrix_ne_zero_of_mul_eq_one {F : Type*} [Field F] {S σ : Type*} [Fintype S] [DecidableEq S] [Fintype σ]
    (M : Matrix S σ F) (G : Matrix σ S F) (h : M * G = 1) :
    ∃ a : S → σ, (M.submatrix id a).det ≠ 0 := by
  classical
  have hsp : Submodule.span F (Set.range M.col) = ⊤ := by
    rw [← Matrix.range_mulVecLin, LinearMap.range_eq_top]
    intro w
    refine ⟨G.mulVec w, ?_⟩
    simp [Matrix.mulVec_mulVec, h]
  obtain ⟨κ, a, ha, hs, hli⟩ := exists_linearIndependent' F M.col
  let b : Module.Basis κ F (S → F) := Module.Basis.mk hli (by rw [hs, hsp])
  let e : S ≃ κ := (Pi.basisFun F S).indexEquiv b
  refine ⟨a ∘ e, ?_⟩
  have hli' : LinearIndependent F (M.submatrix id (a ∘ e)).col := by
    have : (M.submatrix id (a ∘ e)).col = (M.col ∘ a) ∘ e := by
      funext i j; rfl
    rw [this]; exact hli.comp e e.injective
  have := Matrix.linearIndependent_cols_iff_isUnit.mp hli'
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at this
  exact this

theorem exists_isUnit_det_submatrix_of_mul_eq_one {R : Type*} [CommRing R] [IsLocalRing R] {S σ : Type*} [Fintype S] [DecidableEq S] [Fintype σ]
    (M : Matrix S σ R) (G : Matrix σ S R) (h : M * G = 1) :
    ∃ a : S → σ, IsUnit (M.submatrix id a).det := by
  classical
  let f := IsLocalRing.residue R
  have h' : M.map f * G.map f = 1 := by
    rw [← Matrix.map_mul, h, Matrix.map_one f (map_zero f) (map_one f)]
  obtain ⟨a, ha⟩ := exists_det_submatrix_ne_zero_of_mul_eq_one _ _ h'
  refine ⟨a, ?_⟩
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
  have : f (M.submatrix id a).det = ((M.map f).submatrix id a).det := by
    rw [RingHom.map_det]; rfl
  rw [this]; exact ha

theorem exists_isUnit_det_rows_of_mul_eq_one {R : Type*} [CommRing R] [IsLocalRing R] {N ι σ : Type*} [Fintype N] [DecidableEq N]
    [Fintype ι] [DecidableEq ι] [Fintype σ]
    (M : Matrix N σ R) (G : Matrix σ N R) (h : M * G = 1) (s : ι → N) (hs : Function.Injective s) :
    ∃ a : ι → σ, IsUnit (Matrix.of fun i l => M (s i) (a l)).det := by
  have h2 : M.submatrix s id * G.submatrix id s = 1 := by
    ext i i'
    have := congrFun (congrFun h (s i)) (s i')
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id] at this ⊢
    rw [this, Matrix.one_apply, Matrix.one_apply]
    by_cases hi : i = i'
    · subst hi; simp
    · simp [hi, hs.ne hi]
  obtain ⟨a, ha⟩ := exists_isUnit_det_submatrix_of_mul_eq_one _ _ h2
  exact ⟨a, by simpa [Matrix.submatrix] using ha⟩

theorem exists_det_submatrix_ne_zero_of_span_col_eq_top {F : Type*} [Field F] {S σ : Type*} [Fintype S] [DecidableEq S] [Fintype σ]
    (M : Matrix S σ F) (hsp : Submodule.span F (Set.range M.col) = ⊤) :
    ∃ a : S → σ, (M.submatrix id a).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, hs, hli⟩ := exists_linearIndependent' F M.col
  let b : Module.Basis κ F (S → F) := Module.Basis.mk hli (by rw [hs, hsp])
  let e : S ≃ κ := (Pi.basisFun F S).indexEquiv b
  refine ⟨a ∘ e, ?_⟩
  have hli' : LinearIndependent F (M.submatrix id (a ∘ e)).col := by
    have : (M.submatrix id (a ∘ e)).col = (M.col ∘ a) ∘ e := by
      funext i j; rfl
    rw [this]; exact hli.comp e e.injective
  have := Matrix.linearIndependent_cols_iff_isUnit.mp hli'
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at this
  exact this

theorem exists_det_ne_zero_of_linear_relation {F : Type*} [Field F] {N σ ι : Type*} [Fintype N] [DecidableEq N] [Fintype σ] [Fintype ι]
    [DecidableEq ι] (M : Matrix N σ F) (i₁ : N) (lam : N → F) (hl : lam i₁ ≠ 0) (hrel : ∀ j, ∑ n, lam n * M n j = 0)
    (s : ι → N) (hcard : Fintype.card ι + 1 = Fintype.card N) (a : ι → σ)
    (hdet : (Matrix.of fun i l => M (s i) (a l)).det ≠ 0) :
    ∃ b : {n // n ≠ i₁} → σ, (Matrix.of fun i l => M i.1 (b l)).det ≠ 0 := by
  classical
  let M' : {n // n ≠ i₁} → σ → F := fun i => M i.1
  have hsq : LinearIndependent F (fun i => (Matrix.of fun i l => M (s i) (a l)) i) :=
    Matrix.linearIndependent_rows_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  have hsi : LinearIndependent F (fun i => M (s i)) := by
    apply LinearIndependent.of_comp (LinearMap.funLeft F F a)
    convert hsq using 1
    funext i l; rfl
  have hrow : ∀ j, M i₁ j = ∑ n : {n // n ≠ i₁}, (-(lam i₁)⁻¹ * lam n) * M n j := by
    intro j
    have h := hrel j
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)] at h
    have h2 : ∑ n ∈ Finset.univ.erase i₁, lam n * M n j = ∑ n : {n // n ≠ i₁}, lam n * M n j :=
      (Finset.sum_subtype (Finset.univ.erase i₁) (by simp) (fun n => lam n * M n j))
    rw [h2] at h
    have h3 : ∑ n : {n // n ≠ i₁}, (-(lam i₁)⁻¹ * lam n) * M n j = -(lam i₁)⁻¹ * ∑ n : {n // n ≠ i₁}, lam n * M n j := by
      rw [Finset.mul_sum]; congr 1; ext n; ring
    rw [h3, eq_neg_of_add_eq_zero_right h]
    field_simp
  have hspan : Submodule.span F (Set.range fun i => M (s i)) ≤ Submodule.span F (Set.range M') := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    by_cases h : s i = i₁
    · have : M (s i) = ∑ n : {n // n ≠ i₁}, (-(lam i₁)⁻¹ * lam n) • M' n := by
        funext j; rw [h, hrow j]; simp [M', Finset.sum_apply]
      have hm : (∑ n : {n // n ≠ i₁}, (-(lam i₁)⁻¹ * lam n) • M' n) ∈ Submodule.span F (Set.range M') :=
        Submodule.sum_mem _ (fun n _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩))
      have e2 : (fun i => M (s i)) i = ∑ n : {n // n ≠ i₁}, (-(lam i₁)⁻¹ * lam n) • M' n := this
      rw [SetLike.mem_coe, e2]; exact hm
    · exact Submodule.subset_span ⟨⟨s i, h⟩, rfl⟩
  have hM'i : LinearIndependent F M' := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    apply le_antisymm
    · have h1 := finrank_span_eq_card hsi
      have h2 := Submodule.finrank_mono hspan
      have h3 : Fintype.card {n // n ≠ i₁} = Fintype.card ι := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
      rw [h3, ← h1]; exact h2
    · exact finrank_range_le_card _
  have hsp : Submodule.span F (Set.range (Matrix.of M').col) = ⊤ := by
    rw [← Matrix.range_mulVecLin]
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card]
    rw [Matrix.finrank_range_mulVecLin, Matrix.rank_eq_finrank_span_row]
    exact finrank_span_eq_card hM'i
  obtain ⟨b, hb⟩ := exists_det_submatrix_ne_zero_of_span_col_eq_top (Matrix.of M') hsp
  exact ⟨b, by simpa [Matrix.submatrix, M'] using hb⟩

theorem exists_isUnit_det_of_linear_relation {R : Type*} [CommRing R] [IsLocalRing R] {N σ ι : Type*} [Fintype N] [DecidableEq N] [Fintype σ]
    [Fintype ι] [DecidableEq ι] (M : Matrix N σ R) (i₁ : N) (lam : N → R) (hl : IsUnit (lam i₁))
    (hrel : ∀ j, ∑ n, lam n * M n j = 0) (s : ι → N) (hcard : Fintype.card ι + 1 = Fintype.card N) (a : ι → σ)
    (hdet : IsUnit (Matrix.of fun i l => M (s i) (a l)).det) :
    ∃ b : {n // n ≠ i₁} → σ, IsUnit (Matrix.of fun i l => M i.1 (b l)).det := by
  classical
  let f := IsLocalRing.residue R
  have hl' : f (lam i₁) ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hl
  have hrel' : ∀ j, ∑ n, f (lam n) * M.map f n j = 0 := by
    intro j
    have := congrArg f (hrel j)
    rw [map_sum, map_zero] at this
    simpa [Matrix.map_apply, map_mul] using this
  have hdet' : (Matrix.of fun i l => M.map f (s i) (a l)).det ≠ 0 := by
    have h1 : f (Matrix.of fun i l => M (s i) (a l)).det = (Matrix.of fun i l => M.map f (s i) (a l)).det := by
      rw [RingHom.map_det]; rfl
    rw [← h1]; exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hdet
  obtain ⟨b, hb⟩ := exists_det_ne_zero_of_linear_relation (M.map f) i₁ (fun n => f (lam n)) hl' hrel' s hcard a hdet'
  refine ⟨b, ?_⟩
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
  have h1 : f (Matrix.of fun i l => M i.1 (b l)).det = (Matrix.of fun i l => M.map f i.1 (b l)).det := by
    rw [RingHom.map_det]; rfl
  rw [h1]; exact hb

end UnitDeterminants

theorem existsCutCoordUnitMinorYW_of_dropRow (kk : Type u) [Field kk] (hBase : SubalgebraSpectrumProperties kk) (h : ExistsCutCoordUnitMinorDropRow kk) : ExistsCutCoordUnitMinorYW kk := by
  intro K _ _ π ϖ ξ R r t q hE hP hπR hne hs hle hr hcut htϖ hqϖ hkt hkq hct hcq hbd hU
  classical
  obtain ⟨Cc, i₁, a, hC, hrr, hcl, hrow, hdet⟩ := h π ϖ ξ R r t q hE hP hπR hne hs hle hr hcut htϖ hqϖ hkt hkq hct hcq hbd hU
  have hL : IsLocalSubalgebra R := by obtain ⟨A, -, -, hA⟩ := hE; exact (hBase.spec_iff.mp hA).1
  have : IsLocalRing R := hBase.loc_iff.mp hL
  let M : Matrix ({i : Fin Cc.r // i ≠ i₁} ⊕ (Fin Cc.c ⊕ Fin Cc.d)) ({i : Fin Cc.r // i ≠ i₁} ⊕ (Fin Cc.c ⊕ Fin Cc.d)) R :=
    Matrix.of fun n l => ⟨_, hrow n (Finsupp.single (a l) 1)⟩
  have hdetM : ((Matrix.det M : R) : K) =
      Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (logJacobianRowsDrop Cc i₁ (composeList [t, q]) i)) := by
    have := RingHom.map_det R.val.toRingHom M
    rw [show ((Matrix.det M : R) : K) = R.val.toRingHom (Matrix.det M) from rfl, this]
    rfl
  have hMu : IsUnit (Matrix.det M) := (hBase.isU_iff _).mp (by rw [hdetM]; exact hdet)
  have hMG : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hMu
  obtain ⟨b, hb⟩ := UnitDeterminants.exists_isUnit_det_rows_of_mul_eq_one M M⁻¹ hMG Sum.inr Sum.inr_injective
  refine ⟨Cc, fun l => a (b l), hC, hrr, hcl, ?_⟩
  have h2 := (hBase.isU_iff _).mpr hb
  have h3 := RingHom.map_det R.val.toRingHom (Matrix.of fun i l => M (Sum.inr i) (b l))
  rw [show ((Matrix.of fun i l => M (Sum.inr i) (b l)).det : K) =
    R.val.toRingHom (Matrix.of fun i l => M (Sum.inr i) (b l)).det from rfl, h3] at h2
  convert h2 using 2
  ext i l; rfl

noncomputable def logJacobianRows {kk K : Type u} [Field kk] [Field K] [Algebra kk K] {R : Subalgebra kk K} {πR : Set K}
    (C' : Desingularization.LogRegularModels.LogCoordinates R πR) (s : PowerSeriesMap K) : (Fin C'.r ⊕ (Fin C'.c ⊕ Fin C'.d)) → MvPowerSeries s.σ K :=
  Sum.elim (fun i => C ((C'.e i : K)⁻¹) * s.τ (C'.e i)) (logJacobianRowsYW C' s)

def ExistsCutCoordUnitRelationUnitMinor (kk : Type u) [Field kk] : Prop :=
  ∀ {K : Type u} [Field K] [Algebra kk K] (π : Desingularization.LogRegularModels.IdealSheaf kk K) (ϖ : K) (ξ R : Subalgebra kk K) (r : ℕ) (t q : LocalPresentation kk K),
    IsEssentiallyFiniteType R → IsPoint R → π R ⊆ R → (∃ f ∈ π R, f ≠ 0) → ξ ∈ Desingularization.LogRegularModels.spec R → R ≤ ξ → 0 < r → IsSncCut π ϖ ξ R r →
    t.τ ϖ = C ϖ → q.τ ϖ = C ϖ →
    PreservesCoeffs t.τ (R : Set K) → PreservesCoeffs q.τ (R : Set K) → PreservesCoeffs t.τ (closureIdeal ξ R) → PreservesCoeffs q.τ (closureIdeal ξ R) →
    (∀ f ∈ π R, HasCoeffsIn (Desingularization.LogRegularModels.radical R (π R)) ((composeList [t, q]).τ f)) → Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.IsRelativelyLogSubmersive π R ϖ (composeList [t, q]) →
    ∃ (Cc : Desingularization.LogRegularModels.LogCoordinates R (π R)) (lam : (Fin Cc.r ⊕ (Fin Cc.c ⊕ Fin Cc.d)) → K)
      (sr : Fin (Cc.r - 1 + Cc.c + Cc.d) → (Fin Cc.r ⊕ (Fin Cc.c ⊕ Fin Cc.d))) (a : Fin (Cc.r - 1 + Cc.c + Cc.d) → (composeList [t, q]).σ),
      IsSncLogCoord Cc ∧ Cc.r = r ∧ closureIdeal ξ R = Desingularization.LogRegularModels.spanIn R (Set.range fun i => (Cc.e i : K)) ∧
      (∀ n, HasCoeffsIn R (logJacobianRows Cc (composeList [t, q]) n)) ∧ (∀ n, lam n ∈ R) ∧ (∀ i, Desingularization.LogRegularModels.IsUnitIn R (lam (Sum.inl i))) ∧
      (∀ j, ∑ n, lam n * coeff (Finsupp.single j 1) (logJacobianRows Cc (composeList [t, q]) n) = 0) ∧
      Desingularization.LogRegularModels.IsUnitIn R (Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (logJacobianRows Cc (composeList [t, q]) (sr i))))

def dropRowEquiv {r B : Type} (i₁ : r) : ({i : r // i ≠ i₁} ⊕ B) ≃ {n : r ⊕ B // n ≠ Sum.inl i₁} where
  toFun := Sum.elim (fun i => ⟨Sum.inl i.1, fun h => i.2 (Sum.inl_injective h)⟩) (fun j => ⟨Sum.inr j, Sum.inr_ne_inl⟩)
  invFun := fun n => match n with
    | ⟨Sum.inl i, h⟩ => Sum.inl ⟨i, fun e => h (by rw [e])⟩
    | ⟨Sum.inr j, _⟩ => Sum.inr j
  left_inv := by rintro (i | j) <;> rfl
  right_inv := by rintro ⟨i | j, h⟩ <;> rfl

theorem existsCutCoordUnitMinorDropRow_of_unitRelation (kk : Type u) [Field kk] (hBase : SubalgebraSpectrumProperties kk) (h : ExistsCutCoordUnitRelationUnitMinor kk) : ExistsCutCoordUnitMinorDropRow kk := by
  intro K _ _ π ϖ ξ R r t q hE hP hπR hne hs hle hr hcut htϖ hqϖ hkt hkq hct hcq hbd hU
  classical
  obtain ⟨Cc, lam, sr, a, hC, hrr, hcl, hrow, hlR, hlU, hrel, hdet⟩ :=
    h π ϖ ξ R r t q hE hP hπR hne hs hle hr hcut htϖ hqϖ hkt hkq hct hcq hbd hU
  have hL : IsLocalSubalgebra R := by obtain ⟨A, -, -, hA⟩ := hE; exact (hBase.spec_iff.mp hA).1
  have : IsLocalRing R := hBase.loc_iff.mp hL
  have := (composeList [t, q]).fin
  have : Fintype (composeList [t, q]).σ := Fintype.ofFinite _
  have hr0 : 0 < Cc.r := hrr ▸ hr
  let i₁ : Fin Cc.r := ⟨0, hr0⟩
  let M : Matrix (Fin Cc.r ⊕ (Fin Cc.c ⊕ Fin Cc.d)) (composeList [t, q]).σ R :=
    Matrix.of fun n j => ⟨_, hrow n (Finsupp.single j 1)⟩
  let lamR : (Fin Cc.r ⊕ (Fin Cc.c ⊕ Fin Cc.d)) → R := fun n => ⟨lam n, hlR n⟩
  have hl : IsUnit (lamR (Sum.inl i₁)) := (hBase.isU_iff _).mp (hlU i₁)
  have hrel' : ∀ j, ∑ n, lamR n * M n j = 0 := by
    intro j; apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    exact hrel j
  have hcard : Fintype.card (Fin (Cc.r - 1 + Cc.c + Cc.d)) + 1 = Fintype.card (Fin Cc.r ⊕ (Fin Cc.c ⊕ Fin Cc.d)) := by
    simp only [Fintype.card_fin, Fintype.card_sum]; omega
  have hdet' : IsUnit (Matrix.of fun i l => M (sr i) (a l)).det := by
    apply (hBase.isU_iff _).mp
    have h3 := RingHom.map_det R.val.toRingHom (Matrix.of fun i l => M (sr i) (a l))
    rw [show ((Matrix.of fun i l => M (sr i) (a l)).det : K) =
      R.val.toRingHom (Matrix.of fun i l => M (sr i) (a l)).det from rfl, h3]
    convert hdet using 2
    ext i l; rfl
  obtain ⟨b, hb⟩ := UnitDeterminants.exists_isUnit_det_of_linear_relation M (Sum.inl i₁) lamR hl hrel' sr hcard a hdet'
  let e := dropRowEquiv (B := Fin Cc.c ⊕ Fin Cc.d) i₁
  refine ⟨Cc, i₁, fun l => b (e l), hC, hrr, hcl, ?_, ?_⟩
  · rintro (i | j)
    · exact hrow (Sum.inl i.1)
    · exact hrow (Sum.inr j)
  · have hb2 : IsUnit (Matrix.of fun i l => M (e i).1 (b (e l))).det := by
      have := Matrix.det_submatrix_equiv_self e (Matrix.of fun i l => M i.1 (b l))
      rw [← this] at hb; exact hb
    have h2 := (hBase.isU_iff _).mpr hb2
    have h3 := RingHom.map_det R.val.toRingHom (Matrix.of fun i l => M (e i).1 (b (e l)))
    rw [show ((Matrix.of fun i l => M (e i).1 (b (e l))).det : K) =
      R.val.toRingHom (Matrix.of fun i l => M (e i).1 (b (e l))).det from rfl, h3] at h2
    convert h2 using 2
    ext i l
    rcases i with i | j <;> rfl

def LogSubmersiveOfCutUnitMinor (kk : Type u) [Field kk] : Prop :=
  ∀ {K K' : Type u} [Field K] [Algebra kk K] [Field K'] [Algebra kk K'] (π : Desingularization.LogRegularModels.IdealSheaf kk K) (ξ R : Subalgebra kk K)
    (ρ : ξ →ₐ[kk] K') (t q : LocalPresentation kk K) (t' q' : LocalPresentation kk K') (Cc : Desingularization.LogRegularModels.LogCoordinates R (π R))
    (a : (Fin Cc.c ⊕ Fin Cc.d) → (composeList [t, q]).σ),
    IsEssentiallyFiniteType R → ξ ∈ Desingularization.LogRegularModels.spec R → R ≤ ξ → IsResidueMap ξ ρ → IsSncLogCoord Cc → closureIdeal ξ R = Desingularization.LogRegularModels.spanIn R (Set.range fun i => (Cc.e i : K)) →
    Induces ξ ρ t t' → Induces ξ ρ q q' → PreservesCoeffs t.τ (R : Set K) → PreservesCoeffs q.τ (R : Set K) → t.T ∈ R → q.T ∈ R →
    IsPoint (residueImage ρ R) →
    Desingularization.LogRegularModels.IsUnitIn R (Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (logJacobianRowsYW Cc (composeList [t, q]) i))) →
    IsLogSubmersive (fun _ => {1}) (residueImage ρ R) (composeList [t', q'])

theorem radical_eq_of_one_mem {K : Type u} [Field K] {kk : Type u} [Field kk] [Algebra kk K] {R : Subalgebra kk K} {S : Set K}
    (h : (1 : K) ∈ S) : Desingularization.LogRegularModels.radical R S = (R : Set K) := by
  ext f
  refine ⟨fun hf => hf.1, fun hf => ⟨hf, 1, ?_⟩⟩
  rw [pow_one]
  have h1 := Submodule.smul_mem (Submodule.span R S) (⟨f, hf⟩ : R) (Submodule.subset_span h)
  have e : ((⟨f, hf⟩ : R) • (1 : K)) = f := by rw [Subalgebra.smul_def]; simp
  rw [e] at h1
  exact h1

def logCoordOfRadEq {kk K : Type u} [Field kk] [Field K] [Algebra kk K] {R : Subalgebra kk K} {S S' : Set K} (c : Desingularization.LogRegularModels.LogCoordinates R S)
    (h : Desingularization.LogRegularModels.radical R S = Desingularization.LogRegularModels.radical R S') : Desingularization.LogRegularModels.LogCoordinates R S' :=
  { c with bdry := by obtain ⟨a₀, h1, h2, h3⟩ := c.bdry; exact ⟨a₀, h1, h2, h.symm.trans h3⟩ }

theorem isLogSubmersive_congr_of_one_mem {kk K : Type u} [Field kk] [Field K] [Algebra kk K] {R : Subalgebra kk K} {s : PowerSeriesMap K}
    (π π' : Desingularization.LogRegularModels.IdealSheaf kk K) (h : (1 : K) ∈ π R) (h' : (1 : K) ∈ π' R) (H : IsLogSubmersive π R s) : IsLogSubmersive π' R s := by
  obtain ⟨c, a, hu⟩ := H
  exact ⟨logCoordOfRadEq c (by rw [radical_eq_of_one_mem h, radical_eq_of_one_mem h']), a, hu⟩

namespace UnitDeterminants
section
variable {kk : Type u} [Field kk] {K K' : Type u} [Field K] [Algebra kk K] [Field K'] [Algebra kk K']

theorem isUnitIn_of_mul_eq_one {R : Subalgebra kk K} {x y : K} (hx : x ∈ R) (hy : y ∈ R) (h : x * y = 1) : Desingularization.LogRegularModels.IsUnitIn R x := by
  refine ⟨hx, fun h0 => by simp [h0] at h, ?_⟩
  have : x⁻¹ = y := inv_eq_of_mul_eq_one_right h
  rw [this]; exact hy

theorem map_mem_image_of_mem {ξ R : Subalgebra kk K} (ρ : ξ →ₐ[kk] K') (f : ξ) (hf : (f : K) ∈ R) : ρ f ∈ residueImage ρ R := by
  unfold residueImage; rw [Subalgebra.mem_map]; exact ⟨f, hf, rfl⟩

theorem isUnitIn_map_of_isUnitIn {ξ R : Subalgebra kk K} {ρ : ξ →ₐ[kk] K'} (hR : R ≤ ξ) (f : ξ)
    (hf : Desingularization.LogRegularModels.IsUnitIn R (f : K)) : Desingularization.LogRegularModels.IsUnitIn (residueImage ρ R) (ρ f) := by
  have hi : (f : K)⁻¹ ∈ ξ := hR hf.2.2
  have h1 : ρ f * ρ ⟨_, hi⟩ = 1 := by
    rw [← map_mul]
    have : f * ⟨_, hi⟩ = 1 := Subtype.ext (by simp [mul_inv_cancel₀ hf.2.1])
    rw [this, map_one]
  exact isUnitIn_of_mul_eq_one (map_mem_image_of_mem ρ f hf.1) (map_mem_image_of_mem ρ _ hf.2.2) h1

theorem natCast_sub_eq_of_eq_add {n m : ℕ} {t : Cardinal.{u}} (h : (n : Cardinal.{u}) = (m : Cardinal.{u}) + t) :
    t = ((n - m : ℕ) : Cardinal.{u}) := by
  have ht : t < Cardinal.aleph0 := by
    have h1 : t ≤ (n : Cardinal.{u}) := by rw [h]; exact le_add_self
    exact lt_of_le_of_lt h1 (Cardinal.natCast_lt_aleph0 (n := n))
  obtain ⟨t', rfl⟩ := Cardinal.lt_aleph0.mp ht
  have : n = m + t' := by exact_mod_cast h
  subst this
  simp

theorem coeff_word_singleton (q : LocalPresentation kk K) (g : K) (e : (composeList [q]).σ →₀ ℕ) :
    coeff e ((composeList [q]).τ g) = coeff (Finsupp.sumFinsuppEquivProdFinsupp e).1 (q.τ g) := by
  show coeff _ (q.τ (coeff (Finsupp.sumFinsuppEquivProdFinsupp e).2 (C g))) = _
  have : (Finsupp.sumFinsuppEquivProdFinsupp e).2 = 0 := by ext x; exact x.elim
  rw [this, coeff_zero_C]

theorem coeff_word_pair (p q : LocalPresentation kk K) (g : K) (e : (composeList [p, q]).σ →₀ ℕ) :
    coeff e ((composeList [p, q]).τ g) = coeff (Finsupp.sumFinsuppEquivProdFinsupp e).1
      (p.τ (coeff (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp e).2).1 (q.τ g))) := by
  show coeff (Finsupp.sumFinsuppEquivProdFinsupp e).1
    (p.τ (coeff (Finsupp.sumFinsuppEquivProdFinsupp e).2 ((composeList [q]).τ g))) = _
  rw [coeff_word_singleton]

def wordVarsEquiv {p q : LocalPresentation kk K} {p' q' : LocalPresentation kk K'} (h₁ : p'.N = p.N) (h₂ : q'.N = q.N) :
    (composeList [p', q']).σ ≃ (composeList [p, q]).σ :=
  Equiv.sumCongr (finCongr h₁) (Equiv.sumCongr (finCongr h₂) (Equiv.refl Empty))

theorem coeff_word_pair_equivMapDomain {p q : LocalPresentation kk K} {p' q' : LocalPresentation kk K'} (h₁ : p'.N = p.N) (h₂ : q'.N = q.N) (g : K)
    (d : (composeList [p', q']).σ →₀ ℕ) :
    coeff (Finsupp.equivMapDomain (wordVarsEquiv h₁ h₂) d) ((composeList [p, q]).τ g) =
      coeff (Finsupp.equivMapDomain (finCongr h₁) (Finsupp.sumFinsuppEquivProdFinsupp d).1)
        (p.τ (coeff (Finsupp.equivMapDomain (finCongr h₂)
          (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp d).2).1) (q.τ g))) := by
  rw [coeff_word_pair]
  congr 2
  · ext x; rfl
  · congr 2
    ext x; rfl

theorem exists_coeff_word_pair_map_eq {ξ : Subalgebra kk K} {ρ : ξ →ₐ[kk] K'} {p q : LocalPresentation kk K} {p' q' : LocalPresentation kk K'}
    (hp : Induces ξ ρ p p') (hq : Induces ξ ρ q q') :
    ∃ (h₁ : p'.N = p.N) (h₂ : q'.N = q.N), ∀ f : ξ, ∀ d,
      ∃ hf : coeff (Finsupp.equivMapDomain (wordVarsEquiv h₁ h₂) d) ((composeList [p, q]).τ f) ∈ ξ,
        coeff d ((composeList [p', q']).τ (ρ f)) = ρ ⟨_, hf⟩ := by
  obtain ⟨h₁, -, -, hp⟩ := hp
  obtain ⟨h₂, -, -, hq⟩ := hq
  refine ⟨h₁, h₂, fun f d => ?_⟩
  obtain ⟨hf2, e2⟩ := hq f (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp d).2).1
  obtain ⟨hf1, e1⟩ := hp ⟨_, hf2⟩ (Finsupp.sumFinsuppEquivProdFinsupp d).1
  have key := coeff_word_pair_equivMapDomain (p := p) (q := q) h₁ h₂ f d
  refine ⟨key ▸ hf1, ?_⟩
  rw [coeff_word_pair, e2, e1]
  congr 1
  exact Subtype.ext key.symm

noncomputable def imageParams {ξ R : Subalgebra kk K} (hRξ : R ≤ ξ) (ρ : ξ →ₐ[kk] K') {πR : Set K} (C' : Desingularization.LogRegularModels.LogCoordinates R πR)
    (hmem : (∀ l, C'.y l ∈ R) ∧ ∀ l, C'.W l ∈ R) : (Fin C'.c ⊕ Fin C'.d) → K' :=
  Sum.elim (fun l => ρ ⟨C'.y l, hRξ (hmem.1 l)⟩) (fun l => ρ ⟨C'.W l, hRξ (hmem.2 l)⟩)

theorem det_isUnitIn_map_of_det_isUnitIn {ξ R : Subalgebra kk K} (hRξ : R ≤ ξ) (ρ : ξ →ₐ[kk] K') {πR : Set K} (C' : Desingularization.LogRegularModels.LogCoordinates R πR)
    (hmem : (∀ l, C'.y l ∈ R) ∧ ∀ l, C'.W l ∈ R) (s : PowerSeriesMap K) {σ' : Type} (τ' : K' → MvPowerSeries σ' K') (E : σ' ≃ s.σ)
    (H : ∀ f : ξ, ∀ d, ∃ hf : coeff (Finsupp.equivMapDomain E d) (s.τ f) ∈ ξ, coeff d (τ' (ρ f)) = ρ ⟨_, hf⟩)
    (hrow : ∀ n, HasCoeffsIn R (logJacobianRowsYW C' s n)) (a : (Fin C'.c ⊕ Fin C'.d) → s.σ)
    (hdet : Desingularization.LogRegularModels.IsUnitIn R (Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (logJacobianRowsYW C' s i)))) :
    Desingularization.LogRegularModels.IsUnitIn (residueImage ρ R) (Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (E.symm (a l)) 1)
      (τ' (imageParams hRξ ρ C' hmem i)))) := by
  classical
  set U : Matrix (Fin C'.c ⊕ Fin C'.d) (Fin C'.c ⊕ Fin C'.d) K :=
    Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (logJacobianRowsYW C' s i) with hUdef
  have hUξ : ∀ i l, U i l ∈ ξ := fun i l => hRξ (hrow _ _)
  let Mξ : Matrix (Fin C'.c ⊕ Fin C'.d) (Fin C'.c ⊕ Fin C'.d) ξ := Matrix.of fun i l => ⟨U i l, hUξ i l⟩
  have hd : ∀ l, Finsupp.equivMapDomain E (Finsupp.single (E.symm (a l)) 1) = Finsupp.single (a l) 1 := by
    intro l; rw [Finsupp.equivMapDomain_single, Equiv.apply_symm_apply]
  have hent : (Matrix.of fun i l => coeff (Finsupp.single (E.symm (a l)) 1)
      (τ' (imageParams hRξ ρ C' hmem i))) = ρ.toRingHom.mapMatrix Mξ := by
    ext i l
    rcases i with j | j
    · obtain ⟨h1, e1⟩ := H ⟨C'.y j, hRξ (hmem.1 j)⟩ (Finsupp.single (E.symm (a l)) 1)
      simp only [Matrix.of_apply, imageParams, Sum.elim_inl, RingHom.mapMatrix_apply, Matrix.map_apply]
      rw [e1]
      refine congrArg ρ (Subtype.ext ?_)
      simp only [Mξ, Matrix.of_apply, hd, U, logJacobianRowsYW, Sum.elim_inl]
    · obtain ⟨h1, e1⟩ := H ⟨C'.W j, hRξ (hmem.2 j)⟩ (Finsupp.single (E.symm (a l)) 1)
      simp only [Matrix.of_apply, imageParams, Sum.elim_inr, RingHom.mapMatrix_apply, Matrix.map_apply]
      rw [e1]
      refine congrArg ρ (Subtype.ext ?_)
      simp only [Mξ, Matrix.of_apply, hd, U, logJacobianRowsYW, Sum.elim_inr]
  rw [hent, ← RingHom.map_det]
  have hdetξ : ((Matrix.det Mξ : ξ) : K) = Matrix.det U := by
    have := RingHom.map_det ξ.val.toRingHom Mξ
    rw [show ((Matrix.det Mξ : ξ) : K) = ξ.val.toRingHom (Matrix.det Mξ) from rfl, this]
    rfl
  have hu : Desingularization.LogRegularModels.IsUnitIn R ((Matrix.det Mξ : ξ) : K) := by rw [hdetξ]; exact hdet
  exact isUnitIn_map_of_isUnitIn hRξ _ hu
end
end UnitDeterminants

theorem logSmoothBelowCut_of_consequencesOfCut (kk : Type u) [Field kk] (hCoeffSpanProperties : CoeffSpanProperties kk) (hIndF : ResidueMapInducedPresentationProperties kk) (hSubm : LogSubmersiveOfIsUnitLogJacobian kk)
    (hCB : ConsequencesOfCut kk) (hSncLogCoordProperties : SncLogCoordProperties kk) : LogSubmersiveOfCutUnitMinor kk := by
  intro K K' _ _ _ _ π ξ R ρ t q t' q' Cc a hE hs hle hρ hC hcl ht hq hkt hkq htT hqT hPt hu
  classical
  have hcut : IsCutOutByBoundary π ξ R Cc.r 0 := ⟨Cc, ⟨Fin.elim0, fun x => Fin.elim0 x⟩, hC, rfl, by
    rw [hcl]; congr 1; ext x; simp⟩
  obtain ⟨htr, -, -, ⟨C', hC'⟩, -, -⟩ := hCB π ξ R ρ Cc.r 0 hE hs hρ hcut
  have hmemC := hSncLogCoordProperties.mem Cc hE hC
  have hmem : (∀ l, Cc.y l ∈ R) ∧ ∀ l, Cc.W l ∈ R := ⟨fun l => (hmemC.2.1 l).1, hmemC.2.2.1⟩
  obtain ⟨τ', hτ', hτ'm⟩ := hCoeffSpanProperties.word_hom [t', q']
  have hkt' := (hIndF.res ξ ρ t t' R hle ht hkt htT).2
  have hkq' := (hIndF.res ξ ρ q q' R hle hq hkq hqT).2
  have hkw' : PreservesCoeffs (composeList [t', q']).τ (residueImage ρ R : Set K') := hCoeffSpanProperties.word_keeps _ (residueImage ρ R).zero_mem (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h <;> rw [h]
    exacts [hkt', hkq'])
  have hkR' : PreservesCoeffs τ' (residueImage ρ R : Set K') := fun f hf d => by rw [hτ']; exact hkw' f hf d
  have hkw : PreservesCoeffs (composeList [t, q]).τ (R : Set K) := hCoeffSpanProperties.word_keeps _ R.zero_mem (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h <;> rw [h]
    exacts [hkt, hkq])
  have hrow : ∀ n, HasCoeffsIn R (logJacobianRowsYW Cc (composeList [t, q]) n) := by
    rintro (i | i)
    · exact hkw _ (hmem.1 i)
    · exact hkw _ (hmem.2 i)
  obtain ⟨h₁, h₂, H⟩ := UnitDeterminants.exists_coeff_word_pair_map_eq ht hq
  have hdd := UnitDeterminants.det_isUnitIn_map_of_det_isUnitIn hle ρ Cc hmem (composeList [t, q]) (composeList [t', q']).τ (UnitDeterminants.wordVarsEquiv h₁ h₂) H hrow a hu
  have hone : (1 : K') ∈ residueImage ρ R := (residueImage ρ R).one_mem
  have htrd : Algebra.trdeg kk K' = (Fintype.card (Fin Cc.c ⊕ Fin Cc.d) : ℕ) := by
    have h1 := Cc.dim
    rw [h1, add_zero] at htr
    have h2 : ((Cc.r + Cc.c + Cc.d : ℕ) : Cardinal.{u}) = ((Cc.r : ℕ) : Cardinal.{u}) + Algebra.trdeg kk K' := htr
    rw [UnitDeterminants.natCast_sub_eq_of_eq_add h2, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    congr 1; omega
  refine hSubm (fun _ => ({1} : Set K')) (residueImage ρ R) (composeList [t', q']) τ' (UnitDeterminants.imageParams hle ρ Cc hmem) (fun _ => false)
    (fun l => (UnitDeterminants.wordVarsEquiv h₁ h₂).symm (a l)) hPt ⟨C'⟩ (by rintro z rfl; exact hone) ⟨1, rfl, one_ne_zero⟩ hτ' hτ'm hkR'
    ?_ htrd ?_ ?_
  · rintro f rfl d
    rw [show Desingularization.LogRegularModels.radical (residueImage ρ R) ((fun _ => ({1} : Set K')) (residueImage ρ R)) = (residueImage ρ R : Set K') from radical_eq_of_one_mem rfl]
    exact hkR' 1 hone d
  · rintro (j | j)
    · simp only [Bool.false_eq_true, if_false, UnitDeterminants.imageParams, Sum.elim_inl]; exact UnitDeterminants.map_mem_image_of_mem ρ _ (hmem.1 j)
    · simp only [Bool.false_eq_true, if_false, UnitDeterminants.imageParams, Sum.elim_inr]; exact UnitDeterminants.map_mem_image_of_mem ρ _ (hmem.2 j)
  · simp only [Bool.false_eq_true, if_false, hτ']
    exact hdd

namespace UnitDeterminants

theorem coeff_single_one_mul {σ K : Type*} [CommRing K] [DecidableEq σ] (j : σ) (F G : MvPowerSeries σ K) :
    coeff (Finsupp.single j 1) (F * G) =
      coeff (Finsupp.single j 1) F * constantCoeff G + constantCoeff F * coeff (Finsupp.single j 1) G := by
  rw [coeff_mul, Finsupp.antidiagonal_single]
  simp [Finset.Nat.antidiagonal_succ, add_comm]

theorem coeff_single_one_prod_of_constantCoeff_eq_one {σ K ι : Type*} [CommRing K] [DecidableEq σ] [DecidableEq ι] (j : σ) (s : Finset ι)
    (F : ι → MvPowerSeries σ K) (h : ∀ i, constantCoeff (F i) = 1) :
    coeff (Finsupp.single j 1) (∏ i ∈ s, F i) = ∑ i ∈ s, coeff (Finsupp.single j 1) (F i) := by
  induction s using Finset.induction_on with
  | empty => simp [coeff_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, coeff_single_one_mul, ih, h a, map_prod]
    simp [h]

theorem word_pair_expand_eq_C {kk K : Type u} [Field kk] [Field K] [Algebra kk K] (t q : LocalPresentation kk K) (x : K) (ht : t.τ x = C x)
    (hq : q.τ x = C x) : (composeList [t, q]).τ x = C x := by
  classical
  ext e
  rw [UnitDeterminants.coeff_word_pair, hq, coeff_C]
  have hsplit : e = 0 ↔ (Finsupp.sumFinsuppEquivProdFinsupp e).1 = 0 ∧
      (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp e).2).1 = 0 := by
    constructor
    · rintro rfl
      refine ⟨?_, ?_⟩ <;> ext y <;> rfl
    · rintro ⟨h1, h2⟩
      ext z
      obtain z | z | z := z
      · have := DFunLike.congr_fun h1 z
        exact this
      · have := DFunLike.congr_fun h2 z
        exact this
      · exact z.elim
  split_ifs with h
  · rw [ht, coeff_C, coeff_C]
    by_cases h1 : (Finsupp.sumFinsuppEquivProdFinsupp e).1 = 0
    · rw [if_pos h1, if_pos (hsplit.mpr ⟨h1, h⟩)]
    · rw [if_neg h1, if_neg (fun he => h1 (hsplit.mp he).1)]
  · rw [map_zero, map_zero, coeff_C, if_neg (fun he => h (hsplit.mp he).2)]
end UnitDeterminants

def ExistsCutCoordIntegralRowsUnitMinor (kk : Type u) [Field kk] : Prop :=
  ∀ {K : Type u} [Field K] [Algebra kk K] (π : Desingularization.LogRegularModels.IdealSheaf kk K) (ϖ : K) (ξ R : Subalgebra kk K) (r : ℕ) (t q : LocalPresentation kk K),
    IsEssentiallyFiniteType R → IsPoint R → π R ⊆ R → (∃ f ∈ π R, f ≠ 0) → ξ ∈ Desingularization.LogRegularModels.spec R → R ≤ ξ → 0 < r → IsSncCut π ϖ ξ R r →
    t.τ ϖ = C ϖ → q.τ ϖ = C ϖ →
    PreservesCoeffs t.τ (R : Set K) → PreservesCoeffs q.τ (R : Set K) → PreservesCoeffs t.τ (closureIdeal ξ R) → PreservesCoeffs q.τ (closureIdeal ξ R) →
    (∀ f ∈ π R, HasCoeffsIn (Desingularization.LogRegularModels.radical R (π R)) ((composeList [t, q]).τ f)) → Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.IsRelativelyLogSubmersive π R ϖ (composeList [t, q]) →
    ∃ (Cc : Desingularization.LogRegularModels.LogCoordinates R (π R)) (sr : Fin (Cc.r - 1 + Cc.c + Cc.d) → (Fin Cc.r ⊕ (Fin Cc.c ⊕ Fin Cc.d)))
      (a : Fin (Cc.r - 1 + Cc.c + Cc.d) → (composeList [t, q]).σ),
      IsSncLogCoord Cc ∧ Cc.r = r ∧ closureIdeal ξ R = Desingularization.LogRegularModels.spanIn R (Set.range fun i => (Cc.e i : K)) ∧ ϖ = ∏ i, (Cc.e i : K) ∧
      (∀ n, HasCoeffsIn R (logJacobianRows Cc (composeList [t, q]) n)) ∧
      Desingularization.LogRegularModels.IsUnitIn R (Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (logJacobianRows Cc (composeList [t, q]) (sr i))))

theorem existsCutCoordUnitRelationUnitMinor_of_integralRowsUnitMinor (kk : Type u) [Field kk] (hCoeffSpanProperties : CoeffSpanProperties kk) (h : ExistsCutCoordIntegralRowsUnitMinor kk) : ExistsCutCoordUnitRelationUnitMinor kk := by
  intro K _ _ π ϖ ξ R r t q hE hP hπR hne hs hle hr hcut htϖ hqϖ hkt hkq hct hcq hbd hU
  classical
  obtain ⟨Cc, sr, a, hC, hrr, hcl, hϖ, hrow, hdet⟩ :=
    h π ϖ ξ R r t q hE hP hπR hne hs hle hr hcut htϖ hqϖ hkt hkq hct hcq hbd hU
  obtain ⟨τ, hτ, hτm⟩ := hCoeffSpanProperties.word_hom [t, q]
  have hwϖ : (composeList [t, q]).τ ϖ = C ϖ := UnitDeterminants.word_pair_expand_eq_C t q ϖ htϖ hqϖ
  refine ⟨Cc, Sum.elim (fun _ => 1) (fun _ => 0), sr, a, hC, hrr, hcl, hrow, ?_, ?_, ?_, hdet⟩
  · rintro (i | j)
    · exact R.one_mem
    · exact R.zero_mem
  · intro i; exact ⟨R.one_mem, one_ne_zero, by simp⟩
  · intro j
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, one_mul, zero_mul, Finset.sum_const_zero, add_zero]
    have hrowe : ∀ i, logJacobianRows Cc (composeList [t, q]) (Sum.inl i) = C ((Cc.e i : K)⁻¹) * τ (Cc.e i) := by
      intro i; simp only [logJacobianRows, Sum.elim_inl]; rw [hτ]
    have hc1 : ∀ i, constantCoeff (C ((Cc.e i : K)⁻¹) * τ (Cc.e i)) = 1 := by
      intro i; rw [map_mul, constantCoeff_C, hτm]; exact inv_mul_cancel₀ (Cc.e i).ne_zero
    have hprod : ∏ i, (C ((Cc.e i : K)⁻¹) * τ (Cc.e i)) = 1 := by
      rw [Finset.prod_mul_distrib, ← map_prod, ← map_prod, ← hϖ, hτ, hwϖ, ← map_mul, hϖ, ← Finset.prod_mul_distrib,
        Finset.prod_eq_one (fun i _ => inv_mul_cancel₀ (Cc.e i).ne_zero), map_one]
    have := UnitDeterminants.coeff_single_one_prod_of_constantCoeff_eq_one j Finset.univ _ hc1
    rw [hprod, coeff_one, if_neg (by simp)] at this
    simp only [hrowe]
    exact this.symm

namespace UnitDeterminants
theorem rad_singleton_mul_subset {kk K : Type u} [Field kk] [Field K] [Algebra kk K] {R : Subalgebra kk K} {a b : K} (hb : b ∈ R) :
    Desingularization.LogRegularModels.radical R {a * b} ⊆ Desingularization.LogRegularModels.radical R {a} := by
  rintro f ⟨hf, n, hn⟩
  refine ⟨hf, n, ?_⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hn
  rw [← hc]
  have : c • (a * b) = (c * ⟨b, hb⟩ : R) • a := by
    rw [Subalgebra.smul_def, Subalgebra.smul_def]; push_cast; ring
  rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

theorem subset_rad {kk K : Type u} [Field kk] [Field K] [Algebra kk K] {R : Subalgebra kk K} {S : Set K} (h : S ⊆ R) :
    S ⊆ Desingularization.LogRegularModels.radical R S :=
  fun f hf => ⟨h hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩

theorem logCoord_e_mem_ne_zero_subset_rad {kk K : Type u} [Field kk] [Field K] [Algebra kk K] (hSncLogCoordProperties : SncLogCoordProperties kk) {R : Subalgebra kk K} {π : Desingularization.LogRegularModels.IdealSheaf kk K}
    (C' : Desingularization.LogRegularModels.LogCoordinates R (π R)) (hE : IsEssentiallyFiniteType R) (hS : IsSncLogCoord C') (hπR : π R ⊆ R) (j : Fin C'.r) :
    (C'.e j : K) ∈ R ∧ (C'.e j : K) ≠ 0 ∧ π R ⊆ Desingularization.LogRegularModels.radical R {(C'.e j : K)} := by
  classical
  obtain ⟨hmem, -, -, -, hrad⟩ := hSncLogCoordProperties.mem C' hE hS
  refine ⟨(hmem j).1, (C'.e j).ne_zero, ?_⟩
  have h1 : π R ⊆ Desingularization.LogRegularModels.radical R {∏ i, (C'.e i : K)} := by rw [← hrad]; exact subset_rad hπR
  refine h1.trans ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  exact rad_singleton_mul_subset (R.prod_mem fun i _ => (hmem i).1)
end UnitDeterminants

theorem hasCoeffsIn_logJacobianRows {kk : Type u} [Field kk] (hCoeffSpanProperties : CoeffSpanProperties kk) (hKeep : CoeffPreservationProperties kk) (hSncLogCoordProperties : SncLogCoordProperties kk) {K : Type u} [Field K]
    [Algebra kk K] (π : Desingularization.LogRegularModels.IdealSheaf kk K) (R : Subalgebra kk K) (t q : LocalPresentation kk K) (Cc : Desingularization.LogRegularModels.LogCoordinates R (π R)) (hE : IsEssentiallyFiniteType R) (hP : IsPoint R)
    (hπR : π R ⊆ R) (hne : ∃ f ∈ π R, f ≠ 0) (hS : IsSncLogCoord Cc) (hkt : PreservesCoeffs t.τ (R : Set K)) (hkq : PreservesCoeffs q.τ (R : Set K))
    (hbd : ∀ f ∈ π R, HasCoeffsIn (Desingularization.LogRegularModels.radical R (π R)) ((composeList [t, q]).τ f)) : ∀ n, HasCoeffsIn R (logJacobianRows Cc (composeList [t, q]) n) := by
  classical
  obtain ⟨τ, hτ, hτm⟩ := hCoeffSpanProperties.word_hom [t, q]
  have hkw : PreservesCoeffs (composeList [t, q]).τ (R : Set K) := hCoeffSpanProperties.word_keeps _ R.zero_mem (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h <;> rw [h]
    exacts [hkt, hkq])
  have hkR : PreservesCoeffs τ (R : Set K) := fun f hf d => by rw [hτ]; exact hkw f hf d
  have hbd' : ∀ f ∈ π R, HasCoeffsIn (Desingularization.LogRegularModels.radical R (π R)) (τ f) := fun f hf d => by rw [hτ]; exact hbd f hf d
  obtain ⟨-, hy, hW, -⟩ := hSncLogCoordProperties.mem Cc hE hS
  rintro (i | i | i)
  · obtain ⟨h1, h2, h3⟩ := UnitDeterminants.logCoord_e_mem_ne_zero_subset_rad hSncLogCoordProperties Cc hE hS hπR i
    obtain ⟨u, hu, -, hτu⟩ := hKeep.kmono τ hτm hP hkR hπR hne hbd' h1 h2 h3
    have : logJacobianRows Cc (composeList [t, q]) (Sum.inl i) = u := by
      simp only [logJacobianRows, Sum.elim_inl]
      rw [← hτ, hτu, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (Cc.e i).ne_zero, map_one, one_mul]
    rw [this]; exact hu
  · exact hkw _ (hy i).1
  · exact hkw _ (hW i)

theorem logSubmersiveRestrictionAtCut_of_unitMinorYW (kk : Type u) [Field kk] (h1 : ExistsCutCoordUnitMinorYW kk) (h2 : LogSubmersiveOfCutUnitMinor kk) : LogSubmersiveRestrictionAtCut kk := by
  intro K K' _ _ _ _ π ϖ ξ R ρ r t q t' q' hE hP hπR hne hs hle hρ hr hcut ht hq htϖ hqϖ hkt hkq hct hcq htT hqT hPt hbd hU π' h1'
  obtain ⟨Cc, a, hC, -, hcl, hu⟩ := h1 π ϖ ξ R r t q hE hP hπR hne hs hle hr hcut htϖ hqϖ hkt hkq hct hcq hbd hU
  exact isLogSubmersive_congr_of_one_mem (fun _ => {1}) π' rfl h1' (h2 π ξ R ρ t q t' q' Cc a hE hs hle hρ hC hcl ht hq hkt hkq htT hqT hPt hu)

theorem logSmoothRestrictionAtCut_of_unitMinorDropRow (kk : Type u) [Field kk] (hBase : SubalgebraSpectrumProperties kk) (hCoeffSpanProperties : CoeffSpanProperties kk) (hIndF : ResidueMapInducedPresentationProperties kk) (hSubm : LogSubmersiveOfIsUnitLogJacobian kk)
    (hCB : ConsequencesOfCut kk) (hSncLogCoordProperties : SncLogCoordProperties kk) (hRows : ExistsCutCoordUnitMinorDropRow kk) : LogSubmersiveRestrictionAtCut kk :=
  logSubmersiveRestrictionAtCut_of_unitMinorYW kk (existsCutCoordUnitMinorYW_of_dropRow kk hBase hRows) (logSmoothBelowCut_of_consequencesOfCut kk hCoeffSpanProperties hIndF hSubm hCB hSncLogCoordProperties)

theorem logSmoothRestrictionAtCut_of_integralRowsUnitMinor (kk : Type u) [Field kk] (hBase : SubalgebraSpectrumProperties kk) (hCoeffSpanProperties : CoeffSpanProperties kk) (hIndF : ResidueMapInducedPresentationProperties kk) (hSubm : LogSubmersiveOfIsUnitLogJacobian kk)
    (hCB : ConsequencesOfCut kk) (hSncLogCoordProperties : SncLogCoordProperties kk) (hMin : ExistsCutCoordIntegralRowsUnitMinor kk) : LogSubmersiveRestrictionAtCut kk :=
  logSmoothRestrictionAtCut_of_unitMinorDropRow kk hBase hCoeffSpanProperties hIndF hSubm hCB hSncLogCoordProperties (existsCutCoordUnitMinorDropRow_of_unitRelation kk hBase (existsCutCoordUnitRelationUnitMinor_of_integralRowsUnitMinor kk hCoeffSpanProperties hMin))

def ExistsCutCoordUnitMinor (kk : Type u) [Field kk] : Prop :=
  ∀ {K : Type u} [Field K] [Algebra kk K] (π : Desingularization.LogRegularModels.IdealSheaf kk K) (ϖ : K) (ξ R : Subalgebra kk K) (r : ℕ) (t q : LocalPresentation kk K),
    IsEssentiallyFiniteType R → IsPoint R → π R ⊆ R → (∃ f ∈ π R, f ≠ 0) → ξ ∈ Desingularization.LogRegularModels.spec R → R ≤ ξ → 0 < r → IsSncCut π ϖ ξ R r →
    t.τ ϖ = C ϖ → q.τ ϖ = C ϖ →
    PreservesCoeffs t.τ (R : Set K) → PreservesCoeffs q.τ (R : Set K) → PreservesCoeffs t.τ (closureIdeal ξ R) → PreservesCoeffs q.τ (closureIdeal ξ R) →
    (∀ f ∈ π R, HasCoeffsIn (Desingularization.LogRegularModels.radical R (π R)) ((composeList [t, q]).τ f)) → Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.IsRelativelyLogSubmersive π R ϖ (composeList [t, q]) →
    ∃ (Cc : Desingularization.LogRegularModels.LogCoordinates R (π R)) (sr : Fin (Cc.r - 1 + Cc.c + Cc.d) → (Fin Cc.r ⊕ (Fin Cc.c ⊕ Fin Cc.d)))
      (a : Fin (Cc.r - 1 + Cc.c + Cc.d) → (composeList [t, q]).σ),
      IsSncLogCoord Cc ∧ Cc.r = r ∧ closureIdeal ξ R = Desingularization.LogRegularModels.spanIn R (Set.range fun i => (Cc.e i : K)) ∧ ϖ = ∏ i, (Cc.e i : K) ∧
      Desingularization.LogRegularModels.IsUnitIn R (Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (logJacobianRows Cc (composeList [t, q]) (sr i))))

theorem existsCutCoordIntegralRowsUnitMinor_of_existsCutCoordUnitMinor (kk : Type u) [Field kk] (hCoeffSpanProperties : CoeffSpanProperties kk) (hKeep : CoeffPreservationProperties kk) (hSncLogCoordProperties : SncLogCoordProperties kk)
    (h : ExistsCutCoordUnitMinor kk) : ExistsCutCoordIntegralRowsUnitMinor kk := by
  intro K _ _ π ϖ ξ R r t q hE hP hπR hne hs hle hr hcut htϖ hqϖ hkt hkq hct hcq hbd hU
  obtain ⟨Cc, sr, a, hC, hrr, hcl, hϖ, hdet⟩ :=
    h π ϖ ξ R r t q hE hP hπR hne hs hle hr hcut htϖ hqϖ hkt hkq hct hcq hbd hU
  exact ⟨Cc, sr, a, hC, hrr, hcl, hϖ, hasCoeffsIn_logJacobianRows hCoeffSpanProperties hKeep hSncLogCoordProperties π R t q Cc hE hP hπR hne hC hkt hkq hbd, hdet⟩

theorem logSmoothRestrictionAtCut_of_existsCutCoordUnitMinor (kk : Type u) [Field kk] (hBase : SubalgebraSpectrumProperties kk) (hCoeffSpanProperties : CoeffSpanProperties kk) (hKeep : CoeffPreservationProperties kk) (hIndF : ResidueMapInducedPresentationProperties kk)
    (hSubm : LogSubmersiveOfIsUnitLogJacobian kk) (hCB : ConsequencesOfCut kk) (hSncLogCoordProperties : SncLogCoordProperties kk) (hO : ExistsCutCoordUnitMinor kk) : LogSubmersiveRestrictionAtCut kk :=
  logSmoothRestrictionAtCut_of_integralRowsUnitMinor kk hBase hCoeffSpanProperties hIndF hSubm hCB hSncLogCoordProperties (existsCutCoordIntegralRowsUnitMinor_of_existsCutCoordUnitMinor kk hCoeffSpanProperties hKeep hSncLogCoordProperties hO)

end Desingularization.SemistableReduction.LevelSubrings

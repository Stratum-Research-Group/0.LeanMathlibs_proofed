import Desingularization.SemistableReduction.SeriesFamilies.ClosureRestrictionCodim
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.RestrictionMapRename
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.RatioIndependence
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals
universe u

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.RatioIndependence.codimLEAt_of_isRestrictionToClosure (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hM : NormalizedBlowupModelProperties k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hSA : CoeffSpanProperties k) (hSnc : SncLogCoordProperties k)
    (hRB : NormalizedClosureProperties k) (hCB : ConsequencesOfCut k) (hCA : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodIffCodAtEveryPoint k) (hWR : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.RestrictionWordsReduce k)
    (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (K' : Type u) [Field K'] [Algebra k K'] (F' : Desingularization.LogRegularModels.TorusInvariantPair k K' A.j) (c' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F' F'.X)
    (ξ : Subalgebra k A.K) (ρ : ξ →ₐ[k] K') (φ : Desingularization.LogRegularModels.IdealSheaf k A.K) (r c m : ℕ) (hRes : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsRestrictionToClosure A.F F' A.c c' ρ φ)
    (hpp : GermFamilies.ResolutionHypotheses.IsPrincipalUniformizer F') (hφ : Desingularization.LogRegularModels.IsCoherentIdeal A.space φ)
    (hCut : ∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R → IsCutOutByBoundary A.F.π ξ R r c) (h1 : (1 : A.K) ∈ φ ξ) (hcod : A.CodimLE m)
    (z' : Subalgebra k K') (hz' : z' ∈ F'.X) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodimLEAt c' z' m := by
  classical
  have hz'' := hz'
  rw [hRes.X_eq] at hz''
  obtain ⟨z, hbel, -⟩ := hz''
  have hzX := hbel.1
  have hzξ : z ≤ ξ := hbel.2.1
  have hdom := hbel.2.2
  have hzloc := isLocalSubalgebra_of_mem hB hV A.F.var hzX
  have hz'loc := isLocalSubalgebra_of_mem hB hV F'.var hz'
  haveI : IsLocalRing z := hB.loc_iff.mp hzloc
  haveI : IsLocalRing z' := hB.loc_iff.mp hz'loc
  obtain ⟨l, hl, N, n, u, n', u', htr, hmem, hR⟩ := (hCA A m).mp hcod z hzX
  obtain ⟨l', hl', e, hcoef⟩ := hWR A K' F' c' ξ ρ φ hRes z' hz' z hbel l hl
  obtain ⟨T, hT, -⟩ := hSA.word_hom l
  obtain ⟨T', hT', -⟩ := hSA.word_hom l'
  have hξloc := isLocalSubalgebra_of_mem hB hV A.F.var hRes.mem
  have hEξ := isEssentiallyFiniteType_of_mem hV A.F.var hRes.mem
  have hcutξ := hCut ξ hRes.mem le_rfl h1
  obtain ⟨htrK, -, -, -, -, -⟩ := hCB A.F.π ξ ξ ρ r c hEξ (hB.self hξloc) hRes.res hcutξ
  obtain ⟨Cξ, -, hsncC, hCr, -⟩ := hcutξ
  obtain ⟨O, hO, hzO, hOX⟩ := hV.pt A.F.var hzX
  have hξO : ξ ∈ Desingularization.LogRegularModels.spec O := hV.chart_mem A.F.var hOX hRes.mem ((hB.spec_iff.mp hzO).2.1.trans hzξ)
  have hexp : ∀ x ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback A.space A.F.π) z, ∃ a : Fin Cξ.r → ℕ, Desingularization.LogRegularModels.IsUnitIn ξ (x / ∏ i, (Cξ.e i : A.K) ^ a i) := by
    intro x hx
    have h2 := mem_monomials_of_mem_monomials_pull_of_le A.F.idl hO hOX hzO hξO hzξ hx
    exact hSnc.mono Cξ hEξ hsncC x h2.1 h2.2.1 h2.2.2
  choose a ha using fun i => hexp (n i) (hmem i).1
  choose a' ha' using fun i => hexp (n' i) (hmem i).2.1
  obtain ⟨kk, hker, hinj⟩ := exists_kernel_vectors_sum_mul_injective N Cξ.r (fun i l => (a i l : ℤ) - a' i l)
  have hn0 : ∀ i, n i ≠ 0 := fun i => (hmem i).1.2.1
  have hn0' : ∀ i, n' i ≠ 0 := fun i => (hmem i).2.1.2.1
  set pa : Fin (N - Cξ.r) → A.K := fun j => ∏ i, n i ^ (kk j i).toNat * n' i ^ (-kk j i).toNat with hpa_def
  set pb : Fin (N - Cξ.r) → A.K := fun j => ∏ i, n' i ^ (kk j i).toNat * n i ^ (-kk j i).toNat with hpb_def
  have hx : ∀ j, Desingularization.LogRegularModels.IsUnitIn ξ (pa j / pb j) := fun j => by
    rw [hpa_def, hpb_def]; simp only
    rw [prod_pow_toNat_div_prod_eq_prod_div_zpow hn0 hn0' kk j]
    exact isUnitIn_prod_div_zpow_of_sum_mul_sub_eq_zero ξ n n' hn0 hn0' Cξ.e a a' ha ha' kk hker j
  have hpull := pull_subset hB hV A.F.var A.F.idl (z := z)
  have hpa : ∀ j, pa j ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback A.space A.F.π) z := fun j =>
    prod_mem_monomials hpull _ _ fun i _ => mul_mem_monomials (pow_mem_monomials hpull (hmem i).1 _) (pow_mem_monomials hpull (hmem i).2.1 _)
  have hpb : ∀ j, pb j ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback A.space A.F.π) z := fun j =>
    prod_mem_monomials hpull _ _ fun i _ => mul_mem_monomials (pow_mem_monomials hpull (hmem i).2.1 _) (pow_mem_monomials hpull (hmem i).1 _)
  have hxinv : ∀ j, Desingularization.LogRegularModels.IsUnitIn ξ (pb j / pa j) := fun j => by
    have h := hx j
    rw [← inv_div]
    exact ⟨h.2.2, inv_ne_zero h.2.1, by rw [inv_inv]; exact h.1⟩
  obtain ⟨g, hg⟩ := hpp z' hz'
  have hgz' : g ∈ z' := apply_subset_of_isIdealSheaf hB hV F'.var F'.idl hz' (by rw [hg]; exact Submodule.subset_span rfl)
  have hg0 : g ≠ 0 := by
    obtain ⟨O', hO', hz'O', hO'X⟩ := hV.pt F'.var hz'
    obtain ⟨S', -, -, ⟨f, hfS, hf0⟩, hS'⟩ := F'.idl O' hO' hO'X
    intro h0
    have hf : f ∈ F'.π z' := by rw [hS' z' hz'O']; exact Submodule.subset_span hfS
    rw [hg] at hf
    obtain ⟨b, -, hb⟩ := mem_spanIn_singleton_iff.1 hf
    exact hf0 (by rw [hb, h0, mul_zero])
  choose M hMp using fun j => _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.RatioIndependence.exists_pow_mul_residue_div_mem hB hV hRB hCB hRes hφ hCut hz' hbel hg (hpa j) (hpb j) (hx j)
  choose M' hMp' using fun j => _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.RatioIndependence.exists_pow_mul_residue_div_mem hB hV hRB hCB hRes hφ hCut hz' hbel hg (hpb j) (hpa j) (hxinv j)
  set y : Fin (N - Cξ.r) → K' := fun j => ρ ⟨pa j / pb j, (hx j).1⟩ with hy_def
  have hyy : ∀ j, y j * ρ ⟨pb j / pa j, (hxinv j).1⟩ = 1 := fun j => by
    have h0a := (hpa j).2.1
    have h0b := (hpb j).2.1
    rw [hy_def]; simp only
    rw [← map_mul, show (⟨pa j / pb j, (hx j).1⟩ * ⟨pb j / pa j, (hxinv j).1⟩ : ξ) = 1 from
      Subtype.ext (by show pa j / pb j * (pb j / pa j) = 1; field_simp), map_one]
  set UN : Fin (N - Cξ.r) → A.K := fun j => ∏ i, u i ^ (kk j i).toNat * u' i ^ (-kk j i).toNat with hUN_def
  set UD : Fin (N - Cξ.r) → A.K := fun j => ∏ i, u' i ^ (kk j i).toNat * u i ^ (-kk j i).toNat with hUD_def
  have hUN : ∀ j, UN j ∈ z := fun j => Subalgebra.prod_mem _ fun i _ =>
    z.mul_mem (z.pow_mem (hmem i).2.2.1 _) (z.pow_mem (hmem i).2.2.2.1 _)
  have hUD : ∀ j, UD j ∈ z := fun j => Subalgebra.prod_mem _ fun i _ =>
    z.mul_mem (z.pow_mem (hmem i).2.2.2.1 _) (z.pow_mem (hmem i).2.2.1 _)
  set nn : Fin (N - Cξ.r) → K' := fun j => g ^ M j * y j with hnn_def
  set dd : Fin (N - Cξ.r) → K' := fun j => g ^ M j with hdd_def
  set uu : Fin (N - Cξ.r) → K' := fun j => ρ ⟨UN j, hzξ (hUN j)⟩ with huu_def
  set uu' : Fin (N - Cξ.r) → K' := fun j => ρ ⟨UD j, hzξ (hUD j)⟩ with huu'_def
  have hkz := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.RatioIndependence.preservesCoeffs_composeList_of_isPresentationWordAt hC hSA A.c hzX hl
  have hkz' := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.RatioIndependence.preservesCoeffs_composeList_of_isPresentationWordAt hC hSA c' hz' hl'
  have hUC : ∀ (f : A.K) (hf : f ∈ z), HasUnitCoeff z ((composeList l).τ f) → HasUnitCoeff z' ((composeList l').τ (ρ ⟨f, hzξ hf⟩)) := by
    rintro f hf ⟨d, hd⟩
    obtain ⟨hcd, hcd'⟩ := hcoef ⟨f, hzξ hf⟩ d
    refine ⟨Finsupp.equivMapDomain e d, ?_⟩
    rw [hcd']
    exact isUnitIn_of_residueImage_le ρ hdom.1 (isUnitIn_residueImage ρ hRes.res hzξ hd)
  have hUCprod : ∀ (v v' : Fin N → A.K) (hv : ∀ i, v i ∈ z) (hv' : ∀ i, v' i ∈ z)
      (hvu : ∀ i, HasUnitCoeff z ((composeList l).τ (v i))) (hvu' : ∀ i, HasUnitCoeff z ((composeList l).τ (v' i))) (p q : Fin N → ℕ),
      HasUnitCoeff z ((composeList l).τ (∏ i, v i ^ p i * v' i ^ q i)) := by
    intro v v' hv hv' hvu hvu' p q
    rw [← hT, map_prod]
    have c1 : ∀ i, HasCoeffsIn (z : Set A.K) (T (v i)) := fun i => by rw [hT]; exact hkz _ (hv i)
    have c2 : ∀ i, HasCoeffsIn (z : Set A.K) (T (v' i)) := fun i => by rw [hT]; exact hkz _ (hv' i)
    refine hasUnitCoeff_prod z _ _ (fun i _ => ?_) (fun i _ => ?_)
    · rw [map_mul, map_pow, map_pow]; exact hasCoeffsIn_mul z (hasCoeffsIn_pow z (c1 i) _) (hasCoeffsIn_pow z (c2 i) _)
    · rw [map_mul, map_pow, map_pow]
      exact hasUnitCoeff_mul z (hasCoeffsIn_pow z (c1 i) _) (hasCoeffsIn_pow z (c2 i) _)
        (hasUnitCoeff_pow z (c1 i) (by rw [hT]; exact hvu i) _) (hasUnitCoeff_pow z (c2 i) (by rw [hT]; exact hvu' i) _)
  have hucN : ∀ j, HasUnitCoeff z' ((composeList l').τ (uu j)) := fun j =>
    hUC _ (hUN j) (hUCprod u u' (fun i => (hmem i).2.2.1) (fun i => (hmem i).2.2.2.1)
      (fun i => (hmem i).2.2.2.2.1) (fun i => (hmem i).2.2.2.2.2) _ _)
  have hucD : ∀ j, HasUnitCoeff z' ((composeList l').τ (uu' j)) := fun j =>
    hUC _ (hUD j) (hUCprod u' u (fun i => (hmem i).2.2.2.1) (fun i => (hmem i).2.2.1)
      (fun i => (hmem i).2.2.2.2.2) (fun i => (hmem i).2.2.2.2.1) _ _)
  have hmonoN : ∀ j, nn j ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F'.X F'.π) z' := fun j => by
    refine mem_monomials_pull_of_mem_radical hV F'.var hz' hz'loc hg (hMp j) (mul_ne_zero (pow_ne_zero _ hg0)
      (map_ne_zero_of_isUnitIn ρ hRes.res (hx j))) ⟨hgz', M j + M' j, mem_spanIn_singleton_iff.2 ⟨g ^ M' j * ρ ⟨pb j / pa j, (hxinv j).1⟩,
        hMp' j, ?_⟩⟩
    rw [pow_add, hnn_def]; simp only
    linear_combination (-(g ^ M j * g ^ M' j)) * hyy j
  have hmonoD : ∀ j, dd j ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F'.X F'.π) z' := fun j =>
    mem_monomials_pull_of_mem_radical hV F'.var hz' hz'loc hg (z'.pow_mem hgz' _) (pow_ne_zero _ hg0)
      ⟨hgz', M j, mem_spanIn_singleton_iff.2 ⟨1, z'.one_mem, (one_mul _).symm⟩⟩
  have huuz : ∀ j, uu j ∈ z' := fun j => hdom.1 (mem_residueImage ρ hzξ (hUN j))
  have huu'z : ∀ j, uu' j ∈ z' := fun j => hdom.1 (mem_residueImage ρ hzξ (hUD j))
  refine ⟨l', hl', N - Cξ.r, nn, uu, dd, uu', ?_, fun j => ⟨hmonoN j, hmonoD j, huuz j, huu'z j, hucN j, hucD j⟩, ?_⟩
  · have hlt : Algebra.trdeg k K' < Cardinal.aleph0 :=
      lt_of_le_of_lt (self_le_add_left _ _) ((htrK ▸ htr).trans_lt (Cardinal.natCast_lt_aleph0 (n := _)))
    obtain ⟨t0, ht0⟩ := Cardinal.lt_aleph0.mp hlt
    rw [ht0] at htrK ⊢
    rw [htrK] at htr
    have h2 : r + c + t0 ≤ N + m := by exact_mod_cast htr
    have h3 : t0 ≤ N - Cξ.r + m := by omega
    exact_mod_cast h3
  · let ψ : z →+* z' := (ρ.toRingHom.comp (Subalgebra.inclusion hzξ).toRingHom).codRestrict z'
      (fun s => hdom.1 (mem_residueImage ρ hzξ s.2))
    have hψ : ∀ s : z, (ψ s : K') = ρ ⟨s, hzξ s.2⟩ := fun s => rfl
    haveI : IsLocalHom ψ := ⟨fun s hs => by
      have h2 : Desingularization.LogRegularModels.IsUnitIn z' ((ψ s : z') : K') := (isUnitIn_iff_isUnit z' (ψ s)).mpr hs
      rw [hψ] at h2
      exact (isUnitIn_iff_isUnit z s).mp (isUnitIn_of_dominates_residueImage ρ hRes.res hzξ hzloc hdom s.2 h2)⟩
    have hFz : ∀ i, HasCoeffsIn (z : Set A.K) (C (n i)⁻¹ * (composeList l).τ (n i * u i)) := fun i => (hR.1 i).1
    have hGz : ∀ i, HasCoeffsIn (z : Set A.K) (C (n' i)⁻¹ * (composeList l).τ (n' i * u' i)) := fun i => (hR.1 i).2.1
    choose sN hsN hsN1 hsNe using fun j => _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.RatioIndependence.mapsToUnitMultiple_composeList_of_mem_monomials hC hSA hM c' hz' hl' (hmonoN j)
    choose sD hsD hsD1 hsDe using fun j => _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.RatioIndependence.mapsToUnitMultiple_composeList_of_mem_monomials hC hSA hM c' hz' hl' (hmonoD j)
    have eF : ∀ j, C (nn j)⁻¹ * (composeList l').τ (nn j * uu j) = sN j * (composeList l').τ (uu j) := fun j => by
      rw [← hT', ← hT']; exact C_inv_mul_map_mul_eq T' (hmonoN j).2.1 (by rw [hT']; exact hsNe j)
    have eG : ∀ j, C (dd j)⁻¹ * (composeList l').τ (dd j * uu' j) = sD j * (composeList l').τ (uu' j) := fun j => by
      rw [← hT', ← hT']; exact C_inv_mul_map_mul_eq T' (hmonoD j).2.1 (by rw [hT']; exact hsDe j)
    have cT : ∀ f (hf : f ∈ ξ), HasCoeffsIn (ξ : Set A.K) (T f) := fun f hf d => by rw [hT]; exact (hcoef ⟨f, hf⟩ d).1
    have hΦT : ∀ f (hf : f ∈ ξ), mapRenameOfRestriction ξ ρ e.toEmbedding (T f) = T' (ρ ⟨f, hf⟩) := fun f hf => by
      rw [hT, hT']; exact mapRenameOfRestriction_apply_eq_of_coeff ξ ρ e (composeList l).τ (composeList l').τ ⟨f, hf⟩ (hcoef ⟨f, hf⟩)
    refine ratiosAlgIndependentAt_of_mul_laurent_eq z z' ψ e.toEmbedding hR kk hinj _ _ (fun j => ?_) (fun j => ?_) (fun j => ?_) (fun j => ?_)
    · show HasCoeffsIn (z' : Set K') (C (nn j)⁻¹ * (composeList l').τ (nn j * uu j))
      rw [eF j]; exact hasCoeffsIn_mul z' (hsN j) (hkz' _ (huuz j))
    · show HasCoeffsIn (z' : Set K') (C (dd j)⁻¹ * (composeList l').τ (dd j * uu' j))
      rw [eG j]; exact hasCoeffsIn_mul z' (hsD j) (hkz' _ (huu'z j))
    · show HasUnitCoeff z' (C (dd j)⁻¹ * (composeList l').τ (dd j * uu' j))
      rw [eG j]; exact hasUnitCoeff_mul z' (hsD j) (hkz' _ (huu'z j)) (hasUnitCoeff_of_constantCoeff_eq_one z' (hsD1 j)) (hucD j)
    · show C (nn j)⁻¹ * (composeList l').τ (nn j * uu j) * _ = C (dd j)⁻¹ * (composeList l').τ (dd j * uu' j) * _
      have cN : HasCoeffsIn (z : Set A.K) (laurentNumerator (fun i => C (n i)⁻¹ * (composeList l).τ (n i * u i))
          (fun i => C (n' i)⁻¹ * (composeList l).τ (n' i * u' i)) kk j) :=
        hasCoeffsIn_prod z _ _ fun i _ => hasCoeffsIn_mul z (hasCoeffsIn_pow z (hFz i) _) (hasCoeffsIn_pow z (hGz i) _)
      have cD : HasCoeffsIn (z : Set A.K) (laurentDenominator (fun i => C (n i)⁻¹ * (composeList l).τ (n i * u i))
          (fun i => C (n' i)⁻¹ * (composeList l).τ (n' i * u' i)) kk j) :=
        hasCoeffsIn_prod z _ _ fun i _ => hasCoeffsIn_mul z (hasCoeffsIn_pow z (hGz i) _) (hasCoeffsIn_pow z (hFz i) _)
      rw [mapRenameToSubalgebra_eq_mapRenameOfRestriction ξ ρ e.toEmbedding z z' hzξ ψ hψ cN, mapRenameToSubalgebra_eq_mapRenameOfRestriction ξ ρ e.toEmbedding z z' hzξ ψ hψ cD]
      have hnum : laurentNumerator (fun i => C (n i)⁻¹ * (composeList l).τ (n i * u i)) (fun i => C (n' i)⁻¹ * (composeList l).τ (n' i * u' i)) kk j =
          C (pa j)⁻¹ * T (pa j) * T (UN j) := by
        unfold laurentNumerator; simp only [← hT]; exact prod_C_inv_mul_pow_eq T n n' u u' _ _
      have hden : laurentDenominator (fun i => C (n i)⁻¹ * (composeList l).τ (n i * u i)) (fun i => C (n' i)⁻¹ * (composeList l).τ (n' i * u' i)) kk j =
          C (pb j)⁻¹ * T (pb j) * T (UD j) := by
        unfold laurentDenominator; simp only [← hT]; exact prod_C_inv_mul_pow_eq T n' n u' u _ _
      have hI2 := C_inv_mul_mul_mul_eq_of_eq_mul T (UN := UN j) (UD := UD j) (hpb j).2.1 (div_mul_cancel₀ (pa j) (hpb j).2.1).symm
      rw [← hnum, ← hden] at hI2
      have hΦ := congrArg (mapRenameOfRestriction ξ ρ e.toEmbedding) hI2
      have hxi : (pa j / pb j)⁻¹ ∈ ξ := (hx j).2.2
      have hx1 : pa j / pb j ∈ ξ := (hx j).1
      have cNξ := hasCoeffsIn_mono (fun x hx => hzξ hx) cN
      have cDξ := hasCoeffsIn_mono (fun x hx => hzξ hx) cD
      rw [mapRenameOfRestriction_mul ξ ρ _ cNξ (cT _ (hzξ (hUD j))),
        mapRenameOfRestriction_mul ξ ρ _ (hasCoeffsIn_mul ξ (hasCoeffsIn_mul ξ (hasCoeffsIn_C ξ hxi) (cT _ hx1)) cDξ) (cT _ (hzξ (hUN j))),
        mapRenameOfRestriction_mul ξ ρ _ (hasCoeffsIn_mul ξ (hasCoeffsIn_C ξ hxi) (cT _ hx1)) cDξ,
        mapRenameOfRestriction_mul ξ ρ _ (hasCoeffsIn_C ξ hxi) (cT _ hx1), mapRenameOfRestriction_C ξ ρ _ hxi,
        hΦT _ (hzξ (hUD j)), hΦT _ hx1, hΦT _ (hzξ (hUN j)), map_inv_of_isUnitIn ρ (hx j)] at hΦ
      simp only [← hT']
      exact C_inv_mul_eq_of_mul_eq_C_inv_mul T' hΦ

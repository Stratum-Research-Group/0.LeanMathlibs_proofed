import Desingularization.SemistableReduction.SncBlowups.IdealNormOnTube
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.TaylorCoeffIdeal
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableSncModel
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Submodule
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSncModel.idealNorm_eq_of_mem_tube (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (hPt : SeminormPointProperties k) (hI : CoherentIdealProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (a MI : Desingularization.LogRegularModels.IdealSheaf k A.K) (V₀ : Desingularization.LogRegularModels.Model k A.K)
    (hsub : V₀ ⊆ A.space) (hvar : Desingularization.LogRegularModels.IsNormalVariety V₀) (hqa : Desingularization.LogRegularModels.IsCoherentIdeal V₀ a) (hqMI : Desingularization.LogRegularModels.IsCoherentIdeal V₀ MI) (ha : A.IsStable a)
    (hs : ∀ R ∈ V₀, a R ⊆ MI R ∧ MI R ⊆ R)
    (hL : ∀ w ∈ A.F.link, ∀ R ∈ V₀, w.HasCenter R → sSup (w.v '' MI R) ≤ sSup (w.v '' a R)) :
    ∀ w ∈ A.F.tube V₀, Desingularization.LogRegularModels.idealNorm V₀ a w = Desingularization.LogRegularModels.idealNorm V₀ MI w := by
  rintro w ⟨hwR, hw1, R, hR, c⟩
  have hRX := hsub hR
  have u0 : ∀ R' ∈ V₀, w.HasCenter R' → R' = R := fun R' h c' => hPt.cen_uniq A.F.var (hsub h) hRX c' c
  rw [idealNorm_eq_sSup_of_hasCenter hR c u0, idealNorm_eq_sSup_of_hasCenter hR c u0]
  have z := zero_mem_of_isCoherentIdeal A.F.inv ha.1.1 hRX
  have haR : a R ⊆ R := (hs R hR).1.trans (hs R hR).2
  refine le_antisymm (sSup_image_toFun_mono c (hs R hR).1 (hs R hR).2 ⟨0, z⟩) ?_
  have hwX : w ∈ A.F.tube A.space := ⟨hwR, hw1, R, hRX, c⟩
  obtain ⟨R₀, C⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_hasUniqueCenter H hwX
  obtain rfl := C.uniq R hRX c
  have qπ : A.F.IsAdmissibleIdeal A.space A.F.π := (H.so A.K A.j A.F A.c).1.1
  have npos := (C.exists_eq_idealNorm_and_pos_and_le_of_blockChain H qπ).2.1
  have nops := hPt.norm_ops A.F.var A.F.idl A.F.idl ⟨R, hRX, c⟩
  rcases eq_or_lt_of_le nops.2.2.2.2.2.1 with h | h
  · have h1 : (1 : A.K) ∈ A.F.π R := (nops.2.2.2.2.2.2 R hRX c).1 h
    have h1a : (1 : A.K) ∈ a R := by
      rw [_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSncModel.eq_spanIn_one_of_one_mem_uniformizerIdeal A ha.1 hRX (by show (1 : A.K) ∈ Desingularization.LogRegularModels.pullback A.space A.F.π R; rw [_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSncModel.pullback_self hI A A.F.idl hRX]; exact h1)]
      exact subset_span rfl
    calc sSup (w.v '' MI R) ≤ 1 := sSup_image_toFun_le_one c (hs R hR).2 ⟨0, (hs R hR).1 z⟩
      _ = w.v 1 := w.one.symm
      _ ≤ sSup (w.v '' a R) := le_sSup_image_toFun c haR h1a
  · have hlog : Real.log (Desingularization.LogRegularModels.idealNorm A.space A.F.π w) < 0 := Real.log_neg npos h
    have hl0 : Real.log (Desingularization.LogRegularModels.idealNorm A.space A.F.π w) ≠ 0 := ne_of_lt hlog
    have ht : 0 < -1 / Real.log (Desingularization.LogRegularModels.idealNorm A.space A.F.π w) := div_pos_of_neg_of_neg (by norm_num) hlog
    obtain ⟨w', hpow, hcen, hnorm⟩ := hPt.pow w _ ht
    have c' : w'.HasCenter R := (hcen R).2 c
    have hw'L : w' ∈ A.F.link := by
      refine ⟨⟨by rw [hpow.1]; exact hwR, by rw [hpow.1]; exact hw1, R, hRX, c'⟩, ?_⟩
      rw [hnorm A.space A.F.π A.F.var A.F.idl, Real.rpow_def_of_pos npos]
      congr 1; field_simp
    have u0' : ∀ R' ∈ V₀, w'.HasCenter R' → R' = R := fun R' h c'' => u0 R' h ((hcen R').1 c'')
    have key := hL w' hw'L R hR c'
    rw [← idealNorm_eq_sSup_of_hasCenter hR c' u0', ← idealNorm_eq_sSup_of_hasCenter hR c' u0', hnorm V₀ MI hvar hqMI, hnorm V₀ a hvar hqa,
      idealNorm_eq_sSup_of_hasCenter hR c u0, idealNorm_eq_sSup_of_hasCenter hR c u0] at key
    exact (Real.rpow_le_rpow_iff (le_trans (w.nonneg 0) (le_sSup_image_toFun c (hs R hR).2 ((hs R hR).1 z)))
      (le_trans (w.nonneg 0) (le_sSup_image_toFun c haR z)) ht).1 key

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSncModel.isMonomialIdeal_integralClosure_of_subset (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (hS : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.PrincipalizationCalculus k) (hPt : SeminormPointProperties k) (hI : CoherentIdealProperties k) (hMonomialIdealProperties : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.MonomialIdealProperties k) (hIntegralClosureEqOfNormEq : IntegralClosureEqOfNormEq k)
    (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (J σ I I₁ a : Desingularization.LogRegularModels.IdealSheaf k A.K) (hσ : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStablePrincipal A σ)
    (hg : ∀ R ∈ A.space, (1 : A.K) ∉ σ R → Desingularization.LogRegularModels.IsLogRegular A.F.π R ∧ IsPrincipalAt J R)
    (hI0 : A.IsStable I) (hI₁ : A.IsStable I₁) (ha : A.IsStable a)
    (heq : ∀ w ∈ A.F.link, Desingularization.LogRegularModels.idealNorm A.space σ w ≤ Real.exp (-1) * Desingularization.LogRegularModels.idealNorm A.space A.unitIdeal w → HasNeighborhoodOnLink A.F (A.BoundsMutually I A.unitIdeal) w)
    (hw : ∀ w ∈ A.F.link, A.BoundsMutually a I₁ w ∧ A.BoundsMutually I₁ I w) :
    ∀ R ∈ A.space, σ R ⊆ A.F.π R → Desingularization.LogRegularModels.IsMonomialIdeal A.F.π (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal a) R := by
  intro R hRX hσR
  obtain ⟨V₀, hV₀⟩ : ∃ V₀ : Desingularization.LogRegularModels.Model k A.K, V₀ = {R ∈ A.space | σ R ⊆ A.F.π R} := ⟨_, rfl⟩
  have hop := hI.le_open ⟨subset_rfl, fun R hR => let ⟨B, a, _, b, c⟩ := A.F.inv R hR; ⟨B, a, b, c⟩⟩ hσ.1.1.1 A.F.idl
  rw [← hV₀] at hop
  have hV₀o : Desingularization.LogRegularModels.IsOpenSubspace V₀ A.space := hop.1
  have hV₀i : A.F.G.IsCoveredByInvariantCharts V₀ := hop.2 A.F.G A.F.inv hσ.1.1.2.1 A.F.πinv
  have mem : ∀ {R'}, R' ∈ V₀ ↔ R' ∈ A.space ∧ σ R' ⊆ A.F.π R' := by intro R'; rw [hV₀]; rfl
  have hR0 : R ∈ V₀ := mem.2 ⟨hRX, hσR⟩
  have hsub : V₀ ⊆ A.space := fun R' h => (mem.1 h).1
  have good : ∀ R' ∈ V₀, Desingularization.LogRegularModels.IsLogRegular A.F.π R' := by
    intro R' hR'
    by_cases h1 : (1 : A.K) ∈ σ R'
    · exact A.F.reg R' (mem.1 hR').1 ((mem.1 hR').2 h1)
    · exact (hg R' (mem.1 hR').1 h1).1
  have goodP : ∀ R' ∈ V₀, Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback A.space A.F.π) R' := fun R' h =>
    (isLogRegular_congr (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSncModel.pullback_self hI A A.F.idl (hsub h))).2 (good R' h)
  have qres : ∀ {J'}, A.F.IsAdmissibleIdeal A.space J' → A.F.IsAdmissibleIdeal V₀ J' := fun hQ =>
    ⟨fun B c s => hQ.1 B c (s.trans hsub), fun B c i s => hQ.2.1 B c i (s.trans hsub),
      fun R' h => hQ.2.2 R' (hsub h)⟩
  obtain ⟨MI, hqMI, hmm, -⟩ := H.mm A.K A.j A.F A.space V₀ a (H.sm _ _ _) hV₀o hV₀i goodP (qres ha.1)
  have hvar : Desingularization.LogRegularModels.IsNormalVariety V₀ := H.ov A.K V₀ A.space A.F.var hV₀o ⟨R, hR0⟩
  have hL : ∀ w ∈ A.F.link, ∀ R' ∈ V₀, w.HasCenter R' → sSup (w.v '' MI R') ≤ sSup (w.v '' a R') :=
    fun w hwL R' h c => _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSncModel.sSup_image_taylorCoeffIdeal_le_of_mem_link H hS hPt hI A σ I I₁ a MI hσ.1 hI0 hI₁ ha heq hw (mem.1 h).1 (mem.1 h).2
      (hmm R' h).1 hwL c
  have hte := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSncModel.idealNorm_eq_of_mem_tube H hPt hI A a MI V₀ hsub hvar (qres ha.1).1 hqMI.1 ha
    (fun R' h => ⟨subset_of_isTaylorCoeffIdeal (hmm R' h).1, subset_of_isCoherentIdeal hV₀i hqMI.1 h⟩) hL
  have loc := (hIntegralClosureEqOfNormEq A.K A.j A.F A.space V₀ a MI (H.sm _ _ _) hV₀o (qres ha.1).1 hqMI.1 hte).1
  have mono := (hMonomialIdealProperties A).1 V₀ MI hV₀o hV₀i good hqMI
    (fun R' h => (isMonomialIdeal_congr (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSncModel.pullback_self hI A A.F.idl (hsub h))).1 (hmm R' h).2) R hR0
  unfold Desingularization.LogRegularModels.IsMonomialIdeal Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal at mono ⊢
  rw [loc R hR0]; exact mono

end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableSncModel

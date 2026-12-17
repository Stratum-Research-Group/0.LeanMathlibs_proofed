import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.TaylorCoeffIdealsOnTubes
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncModelOfResolvable
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Submodule
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem idealNorm_eq_of_sSup_image_le_on_tube (H : LocalResolutionHypotheses k) (hPt : ValuativePointProperties k) (hI : IdealSheafProperties k) (A : LocalizedFrame k) (a MI : IdealSheaf k A.K) (V₀ : BirationalSpace k A.K)
    (hsub : V₀ ⊆ A.space) (hvar : IsNormalSeparatedVariety V₀) (hqa : IsCoherentIdeal V₀ a) (hqMI : IsCoherentIdeal V₀ MI) (ha : A.IsStable a)
    (hs : ∀ R ∈ V₀, a R ⊆ MI R ∧ MI R ⊆ R)
    (hL : ∀ w ∈ A.F.normalizedTube, ∀ R ∈ V₀, w.HasCenterOn R → sSup (w.v '' MI R) ≤ sSup (w.v '' a R)) :
    ∀ w ∈ A.F.tube V₀, idealNorm V₀ a w = idealNorm V₀ MI w := by
  rintro w ⟨hwR, hw1, R, hR, c⟩
  have hRX := hsub hR
  have u0 : ∀ R' ∈ V₀, w.HasCenterOn R' → R' = R := fun R' h c' => hPt.cen_uniq A.F.var (hsub h) hRX c' c
  rw [idealNorm_eq_sSup_of_unique_center hR c u0, idealNorm_eq_sSup_of_unique_center hR c u0]
  have z := zero_mem_of_isCoherentIdeal A.F.inv ha.1.1 hRX
  have haR : a R ⊆ R := (hs R hR).1.trans (hs R hR).2
  refine le_antisymm (sSup_image_toFun_mono c (hs R hR).1 (hs R hR).2 ⟨0, z⟩) ?_
  have hwX : w ∈ A.F.tube A.space := ⟨hwR, hw1, R, hRX, c⟩
  obtain ⟨R₀, C⟩ := exists_hasUniqueCenter H hwX
  obtain rfl := C.uniq R hRX c
  have qπ : A.F.IsAdmissibleIdeal A.space A.F.π := (H.so A.K A.j A.F A.c).1.1
  have npos := (C.exists_eq_idealNorm_and_pos_and_le H qπ).2.1
  have nops := hPt.norm_ops A.F.var A.F.idl A.F.idl ⟨R, hRX, c⟩
  rcases eq_or_lt_of_le nops.2.2.2.2.2.1 with h | h
  · have h1 : (1 : A.K) ∈ A.F.π R := (nops.2.2.2.2.2.2 R hRX c).1 h
    have h1a : (1 : A.K) ∈ a R := by
      rw [eq_spanIn_one_of_one_mem_boundaryIdeal A ha.1 hRX (by show (1 : A.K) ∈ pullback A.space A.F.π R; rw [pullback_self hI A A.F.idl hRX]; exact h1)]
      exact subset_span rfl
    calc sSup (w.v '' MI R) ≤ 1 := sSup_image_toFun_le_one c (hs R hR).2 ⟨0, (hs R hR).1 z⟩
      _ = w.v 1 := w.one.symm
      _ ≤ sSup (w.v '' a R) := le_sSup_image_toFun c haR h1a
  · have hlog : Real.log (idealNorm A.space A.F.π w) < 0 := Real.log_neg npos h
    have hl0 : Real.log (idealNorm A.space A.F.π w) ≠ 0 := ne_of_lt hlog
    have ht : 0 < -1 / Real.log (idealNorm A.space A.F.π w) := div_pos_of_neg_of_neg (by norm_num) hlog
    obtain ⟨w', hpow, hcen, hnorm⟩ := hPt.pow w _ ht
    have c' : w'.HasCenterOn R := (hcen R).2 c
    have hw'L : w' ∈ A.F.normalizedTube := by
      refine ⟨⟨by rw [hpow.1]; exact hwR, by rw [hpow.1]; exact hw1, R, hRX, c'⟩, ?_⟩
      rw [hnorm A.space A.F.π A.F.var A.F.idl, Real.rpow_def_of_pos npos]
      congr 1; field_simp
    have u0' : ∀ R' ∈ V₀, w'.HasCenterOn R' → R' = R := fun R' h c'' => u0 R' h ((hcen R').1 c'')
    have key := hL w' hw'L R hR c'
    rw [← idealNorm_eq_sSup_of_unique_center hR c' u0', ← idealNorm_eq_sSup_of_unique_center hR c' u0', hnorm V₀ MI hvar hqMI, hnorm V₀ a hvar hqa,
      idealNorm_eq_sSup_of_unique_center hR c u0, idealNorm_eq_sSup_of_unique_center hR c u0] at key
    exact (Real.rpow_le_rpow_iff (le_trans (w.nonneg 0) (le_sSup_image_toFun c (hs R hR).2 ((hs R hR).1 z)))
      (le_trans (w.nonneg 0) (le_sSup_image_toFun c haR z)) ht).1 key

theorem isMonomialIdeal_integralClosureIdeal_of_isStablePrincipal (H : LocalResolutionHypotheses k) (hS : MonomializationCalculus k) (hPt : ValuativePointProperties k) (hI : IdealSheafProperties k) (hMonomialIdealProperties : MonomialIdealProperties k) (hIntegralClosureEqOfNormEq : IntegralClosureEqOfNormEq k)
    (A : LocalizedFrame k) (J σ I I₁ a : IdealSheaf k A.K) (hσ : IsStablePrincipal A σ)
    (hg : ∀ R ∈ A.space, (1 : A.K) ∉ σ R → IsLogRegular A.F.π R ∧ IsPrincipalAt J R)
    (hI0 : A.IsStable I) (hI₁ : A.IsStable I₁) (ha : A.IsStable a)
    (heq : ∀ w ∈ A.F.normalizedTube, idealNorm A.space σ w ≤ Real.exp (-1) * idealNorm A.space A.oneIdeal w → IsEventuallyOnNormalizedTube A.F (A.IsEquivalentAt I A.oneIdeal) w)
    (hw : ∀ w ∈ A.F.normalizedTube, A.IsEquivalentAt a I₁ w ∧ A.IsEquivalentAt I₁ I w) :
    ∀ R ∈ A.space, σ R ⊆ A.F.π R → IsMonomialIdeal A.F.π (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal a) R := by
  intro R hRX hσR
  obtain ⟨V₀, hV₀⟩ : ∃ V₀ : BirationalSpace k A.K, V₀ = {R ∈ A.space | σ R ⊆ A.F.π R} := ⟨_, rfl⟩
  have hop := hI.le_open ⟨subset_rfl, fun R hR => let ⟨B, a, _, b, c⟩ := A.F.inv R hR; ⟨B, a, b, c⟩⟩ hσ.1.1.1 A.F.idl
  rw [← hV₀] at hop
  have hV₀o : IsOpenIn V₀ A.space := hop.1
  have hV₀i : A.F.G.IsCoveredByGradedCharts V₀ := hop.2 A.F.G A.F.inv hσ.1.1.2.1 A.F.πinv
  have mem : ∀ {R'}, R' ∈ V₀ ↔ R' ∈ A.space ∧ σ R' ⊆ A.F.π R' := by intro R'; rw [hV₀]; rfl
  have hR0 : R ∈ V₀ := mem.2 ⟨hRX, hσR⟩
  have hsub : V₀ ⊆ A.space := fun R' h => (mem.1 h).1
  have good : ∀ R' ∈ V₀, IsLogRegular A.F.π R' := by
    intro R' hR'
    by_cases h1 : (1 : A.K) ∈ σ R'
    · exact A.F.reg R' (mem.1 hR').1 ((mem.1 hR').2 h1)
    · exact (hg R' (mem.1 hR').1 h1).1
  have goodP : ∀ R' ∈ V₀, IsLogRegular (pullback A.space A.F.π) R' := fun R' h =>
    (isLogRegular_congr (pullback_self hI A A.F.idl (hsub h))).2 (good R' h)
  have qres : ∀ {J'}, A.F.IsAdmissibleIdeal A.space J' → A.F.IsAdmissibleIdeal V₀ J' := fun hQ =>
    ⟨fun B c s => hQ.1 B c (s.trans hsub), fun B c i s => hQ.2.1 B c i (s.trans hsub),
      fun R' h => hQ.2.2 R' (hsub h)⟩
  obtain ⟨MI, hqMI, hmm, -⟩ := H.mm A.K A.j A.F A.space V₀ a (H.sm _ _ _) hV₀o hV₀i goodP (qres ha.1)
  have hvar : IsNormalSeparatedVariety V₀ := H.ov A.K V₀ A.space A.F.var hV₀o ⟨R, hR0⟩
  have hL : ∀ w ∈ A.F.normalizedTube, ∀ R' ∈ V₀, w.HasCenterOn R' → sSup (w.v '' MI R') ≤ sSup (w.v '' a R') :=
    fun w hwL R' h c => sSup_image_taylorCoeffIdeal_le_of_mem_normalizedTube H hS hPt hI A σ I I₁ a MI hσ.1 hI0 hI₁ ha heq hw (mem.1 h).1 (mem.1 h).2
      (hmm R' h).1 hwL c
  have hte := idealNorm_eq_of_sSup_image_le_on_tube H hPt hI A a MI V₀ hsub hvar (qres ha.1).1 hqMI.1 ha
    (fun R' h => ⟨subset_of_isTaylorCoeffIdeal (hmm R' h).1, ideal_subset hV₀i hqMI.1 h⟩) hL
  have loc := (hIntegralClosureEqOfNormEq A.K A.j A.F A.space V₀ a MI (H.sm _ _ _) hV₀o (qres ha.1).1 hqMI.1 hte).1
  have mono := (hMonomialIdealProperties A).1 V₀ MI hV₀o hV₀i good hqMI
    (fun R' h => (isMonomialIdeal_congr (pullback_self hI A A.F.idl (hsub h))).1 (hmm R' h).2) R hR0
  unfold IsMonomialIdeal Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal at mono ⊢
  rw [loc R hR0]; exact mono

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncModelOfResolvable

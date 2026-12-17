import Foliation.AllRanks.Global.LocalGoodness.PreGoodOfListedPiece
import Foliation.AllRanks.Global.LocalGoodness.FreeOnSpanningCover
import Foliation.AllRanks.Global.InvariantIdeals.AdmissibleCoverFiniteness

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isKummerDatum_append_units {K : IntermediateField k E} {A : Subalgebra k E} {piA : Ideal A} {r' t : ℕ}
    {G : Fin r' → E} {m : ℕ} {h : Fin t → E} {e : Fin t → ℕ} (hD : KummerCharts.IsKummerDatum K A piA G m h e)
    {u : Fin t → E} (hu : ∀ a, u a ≠ 0 ∧ u a ∈ A ∧ (u a)⁻¹ ∈ A) :
    KummerCharts.IsKummerDatum K A piA G m (Fin.append h u) (Fin.append e e) where
  isAlgClosed_base := hD.isAlgClosed_base
  charZero_base := hD.charZero_base
  isAlgClosed_ambient := hD.isAlgClosed_ambient
  fg := hD.fg
  isIntegrallyClosed := hD.isIntegrallyClosed
  mem_functionField := hD.mem_functionField
  exists_eq_div := hD.exists_eq_div
  rootDegree_pos := hD.rootDegree_pos
  equationOrder_pos := fun a ↦ by
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) a
    · simpa using hD.equationOrder_pos i
    · rw [Fin.append_right]; exact hD.equationOrder_pos i
  frame_mem_ne_zero := hD.frame_mem_ne_zero
  equation_mem_ne_zero := fun a ↦ by
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) a
    · simpa using hD.equation_mem_ne_zero i
    · simp only [Fin.append_right]; exact ⟨hD.mem_functionField _ (hu i).2.1, (hu i).1⟩
  isUnit_localizationAt_of_not_le := fun p hp hpi ↦ by
    obtain ⟨h1, h2⟩ := hD.isUnit_localizationAt_of_not_le p hp hpi
    refine ⟨h1, fun a ↦ ?_⟩
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) a
    · simpa using h2 i
    · simp only [Fin.append_right]
      exact ⟨KummerCharts.mem_localizationAt_of_mem A p hp (hu i).2.1, KummerCharts.mem_localizationAt_of_mem A p hp (hu i).2.2⟩

theorem ratio_mem_of_equations_eq {K : IntermediateField k E} {A : Subalgebra k K} {x y : K} (hy : y ≠ 0)
    (hxy : ∀ R ∈ spec A, spanIn R {x} = spanIn R {y}) : x / y ∈ A := by
  rw [Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_iff_forall_mem_spec]
  intro R hR
  have hx : x ∈ (Submodule.span R {y} : Set K) := by
    have := hxy R hR
    unfold spanIn at this
    rw [← this]; exact Submodule.subset_span rfl
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (SetLike.mem_coe.1 hx)
  have hr' : (r : K) * y = x := by rw [← hr]; rfl
  have : x / y = (r : K) := by rw [← hr', mul_div_cancel_right₀ _ hy]
  rw [this]; exact r.2

def valuationCenterIdeal (C : Subalgebra k E) (K' : IntermediateField k E) (μ : AddValuation K' (WithTop ℤ))
    (hC : ∀ x ∈ C, x ∈ InvariantIdeals.valuationRingIn K' μ) : Ideal C where
  carrier := {c | (c : E) ∈ InvariantIdeals.valuationMaximalIdealIn K' μ}
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨K'.add_mem hx hy, ?_⟩
    have := μ.map_add ⟨x, hx⟩ ⟨y, hy⟩
    exact lt_of_lt_of_le (lt_min hx' hy') this
  zero_mem' := ⟨K'.zero_mem, by
    show (0 : WithTop ℤ) < μ 0
    rw [AddValuation.map_zero]; exact WithTop.coe_lt_top 0⟩
  smul_mem' := by
    rintro c x ⟨hx, hx'⟩
    obtain ⟨hc, hc'⟩ := hC c c.2
    refine ⟨K'.mul_mem hc hx, ?_⟩
    show (0 : WithTop ℤ) < μ (⟨c, hc⟩ * ⟨x, hx⟩)
    rw [AddValuation.map_mul]
    exact lt_of_lt_of_le hx' (le_add_of_nonneg_left hc')

theorem valuationCenterIdeal_isPrime (C : Subalgebra k E) (K' : IntermediateField k E) (μ : AddValuation K' (WithTop ℤ))
    (hC : ∀ x ∈ C, x ∈ InvariantIdeals.valuationRingIn K' μ) : (valuationCenterIdeal C K' μ hC).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one]
    rintro ⟨h1, h1'⟩
    have : μ ⟨((1 : C) : E), h1⟩ = 0 := by
      have : (⟨((1 : C) : E), h1⟩ : K') = 1 := Subtype.ext (by simp)
      rw [this, AddValuation.map_one]
    rw [this] at h1'; exact lt_irrefl _ h1'
  · intro x y hxy
    obtain ⟨hxyK, hxy'⟩ := hxy
    obtain ⟨hx, hx0⟩ := hC x x.2
    obtain ⟨hy, hy0⟩ := hC y y.2
    by_contra hcon
    simp only [not_or] at hcon
    obtain ⟨hnx, hny⟩ := hcon
    have ex : μ ⟨x, hx⟩ = 0 := le_antisymm (not_lt.1 fun h ↦ hnx ⟨hx, h⟩) hx0
    have ey : μ ⟨y, hy⟩ = 0 := le_antisymm (not_lt.1 fun h ↦ hny ⟨hy, h⟩) hy0
    have : μ ⟨((x * y : C) : E), hxyK⟩ = μ (⟨x, hx⟩ * ⟨y, hy⟩) := rfl
    rw [this, AddValuation.map_mul, ex, ey, add_zero] at hxy'
    exact lt_irrefl _ hxy'

theorem exists_prime_over_of_isFiniteEtaleOver {C' Cc : Subalgebra k E} (hle : C' ≤ Cc) (hfe : KummerCharts.IsFiniteEtaleOver hle)
    (Q : Ideal C') (hQ : Q.IsPrime) :
    ∃ Qc : Ideal Cc, Qc.IsPrime ∧ ∀ x : C', (x ∈ Q ↔ (⟨x, hle x.2⟩ : Cc) ∈ Qc) := by
  letI := KummerCharts.algebraOfLE hle
  haveI : Module.Finite C' Cc := hfe.1
  haveI : Algebra.IsIntegral C' Cc := Algebra.IsIntegral.of_finite _ _
  have hinj : Function.Injective (algebraMap C' Cc) := Subalgebra.inclusion_injective hle
  obtain ⟨Qc, hQc, hc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain Q
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le)
  refine ⟨Qc, hQc, fun x ↦ ?_⟩
  rw [← hc]
  rfl

def TsharpLocalToGlobal (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) : Prop :=
  CharZero k → Algebra.IsAlgebraic K E →
  ∀ (C : Subalgebra k E) (P : Set E), C.FG → (∀ x ∈ K, x ∈ InvariantIdeals.fractionFieldIn C) → P ⊆ C →
    (∀ Q : Ideal C, Q.IsPrime → ∃ g : C, g ∉ Q ∧
      Module.Free (InvariantIdeals.awayIn C g) (InvariantIdeals.foliationLogDerivations K F (InvariantIdeals.awayIn C g) P) ∧
      Module.Finite (InvariantIdeals.awayIn C g) (InvariantIdeals.foliationLogDerivations K F (InvariantIdeals.awayIn C g) P)) →
    Module.Projective C (InvariantIdeals.foliationLogDerivations K F C P) ∧ Module.Finite C (InvariantIdeals.foliationLogDerivations K F C P)

variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem goodStarIndepOfTrivialisation_of_finerCover_etaleDescent_kummerData_localToGlobal (hg1 : GoodStarFinerCover K F X π) (hg2 : GoodStarEtaleDescent K F X π)
    (hKD : TrivializedAffineKummerData K F X π) (hLoc : TsharpLocalToGlobal K F) : GoodStarIndepOfTrivialisation K F X π := by
  intro hS ff V La A h h' hL hAh hAh' hG'
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hpi := pull_principal_of_isFrameOpen_of_isNormalVariety hS.2.2.2.2.1 ff hL.1
  let N := identityEtaleNbhd (V := V) hAh.1 hAh.2.1
  have hPA : piGens K X π A ⊆ Statement.mapToExtension K A := piGens_subset K X π A
  let u : Fin La.length → E := fun a ↦ (((h' a / h a : K)) : E)
  have hu : ∀ a, u a ≠ 0 ∧ u a ∈ Statement.mapToExtension K A ∧ (u a)⁻¹ ∈ Statement.mapToExtension K A := by
    intro a
    have h0 := (hAh.2.2 a).1
    have h0' := (hAh'.2.2 a).1
    have e1 : ∀ R ∈ spec A, spanIn R {h' a} = spanIn R {h a} := fun R hR ↦ by
      rw [← (hAh'.2.2 a).2 R hR, (hAh.2.2 a).2 R hR]
    refine ⟨?_, ?_, ?_⟩
    · simp [u, h0, h0']
    · exact Subalgebra.mem_map.2 ⟨_, ratio_mem_of_equations_eq h0 e1, rfl⟩
    · refine Subalgebra.mem_map.2 ⟨_, ratio_mem_of_equations_eq h0' (fun R hR ↦ (e1 R hR).symm), ?_⟩
      simp [u]
  have hD := hKD hS ff V La A h hL hAh
  have hD' := hKD hS ff V La A h' hL hAh'
  have hDa := isKummerDatum_append_units hD hu
  obtain ⟨-, h1, h2, hfe1, -⟩ := KummerCharts.kummerChartChangeOfTrivialization K (Statement.mapToExtension K A) _ (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order hD u hu
  have hh' : (fun a ↦ u a * toEFamily h a) = toEFamily h' := by
    funext a
    have h0 := (hAh.2.2 a).1
    simp only [u, toEFamily]
    rw [← IntermediateField.coe_mul, div_mul_cancel₀ _ h0]
  have h2' : frameKummerChart ff A La h' ≤
      KummerCharts.kummerChart K (Statement.mapToExtension K A) (toEFamily ff.equations) ff.rootDegree (Fin.append (toEFamily h) u) (Fin.append La.order La.order) := by
    show KummerCharts.kummerChart K (Statement.mapToExtension K A) (toEFamily ff.equations) ff.rootDegree (toEFamily h') La.order ≤ _
    rw [← hh']; exact h2
  have hadm0 := KummerCharts.kummerChart_isAdmissibleCover K (Statement.mapToExtension K A) (piGens K X π A) (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order hD hPA
  have hadm1 := KummerCharts.kummerChart_isAdmissibleCover K (Statement.mapToExtension K A) (piGens K X π A) (toEFamily ff.equations) ff.rootDegree (toEFamily h') La.order hD' hPA
  have hadmC := KummerCharts.kummerChart_isAdmissibleCover K (Statement.mapToExtension K A) (piGens K X π A) (toEFamily ff.equations) ff.rootDegree _ _ hDa hPA
  have hfr : InvariantIdeals.fractionFieldIn (frameKummerChart ff A La h') ≤ InvariantIdeals.fractionFieldIn
      (KummerCharts.kummerChart K (Statement.mapToExtension K A) (toEFamily ff.equations) ff.rootDegree (Fin.append (toEFamily h) u) (Fin.append La.order La.order)) :=
    IntermediateField.adjoin_le_iff.2 fun x hx ↦ IntermediateField.subset_adjoin _ _ (h2' hx)
  obtain ⟨hGc, -⟩ := hg1 hS V hpi N _ _ hadm1 hadmC hfr hG'
  have hCcn := (KummerCharts.kummerChartNormalFiniteEtaleOff K (Statement.mapToExtension K A) _ (toEFamily ff.equations) ff.rootDegree _ _ hDa).1
  have het : InvariantIdeals.IsEtaleOver (frameKummerChart ff A La h)
      (KummerCharts.kummerChart K (Statement.mapToExtension K A) (toEFamily ff.equations) ff.rootDegree (Fin.append (toEFamily h) u) (Fin.append La.order La.order)) :=
    ⟨h1, hfe1.2⟩
  obtain ⟨-, hloc⟩ := hg2 hS V hpi N _ _ hadm0 hCcn het
  obtain ⟨hfree, hpg2⟩ := hloc hGc.1 hGc.2.2
  show InvariantIdeals.IsFoliationGoodProjective K F (KummerCharts.kummerChart K (Statement.mapToExtension K A) (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order) (piGens K X π A)
  have hover := exists_prime_over_of_isFiniteEtaleOver h1 hfe1
  have hAC : Statement.mapToExtension K A ≤ KummerCharts.kummerChart K (Statement.mapToExtension K A) (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order := KummerCharts.le_kummerChart K (Statement.mapToExtension K A) _ _ _ _ (mem_of_mem_toE K A)
  have hPC := piGens_subset_frameKummerChart ff A La h
  have hfg := (InvariantIdeals.admissibleCover_fg_integrallyClosed hD.fg hadm0).1
  have hKC : ∀ x ∈ K, x ∈ InvariantIdeals.fractionFieldIn (KummerCharts.kummerChart K (Statement.mapToExtension K A) (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order) := by
    intro x hx
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hD.exists_eq_div x hx
    exact div_mem (IntermediateField.subset_adjoin _ _ (hAC ha)) (IntermediateField.subset_adjoin _ _ (hAC hb))
  obtain ⟨hproj, hfin⟩ := hLoc hS.2.1 hS.2.2.2.1 _ _ hfg hKC hPC (by
    intro Q hQ
    obtain ⟨Qc, hQc, hc⟩ := hover Q hQ
    obtain ⟨g, hgQ, hfr, hfn⟩ := hfree Qc hQc
    exact ⟨g, fun hgQ' ↦ hgQ (h1 g.2) ((hc g).1 hgQ'), hfr, hfn⟩)
  refine ⟨hproj, hfin, ?_⟩
  intro μ hμ
  obtain ⟨Qc, hQc, hc⟩ := hover _ (valuationCenterIdeal_isPrime _ _ μ hμ.2.1)
  refine hpg2 μ hμ ⟨Qc, hQc, fun a ha ↦ ?_⟩
  constructor
  · rintro ⟨ha', hq⟩
    exact (hc ⟨a, ha⟩).2 hq
  · intro hm
    exact ⟨h1 ha, (hc ⟨a, ha⟩).1 hm⟩

end Foliation.AllRanks.Global.LocalGoodness

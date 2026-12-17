import Foliation.AllRanks.Global.EtaleSpreading.StalkIsLocalization
import Foliation.AllRanks.Global.EtaleSpreading.GoodStarOfLocalData
import Foliation.AllRanks.Global.LocalGoodness.LogTangentLocalisation
import Foliation.AllRanks.Global.LocalGoodness.LogTangentBasicOpens
import Foliation.AllRanks.Global.LocalGoodness.FreeOnSpanningCover
import Foliation.AllRanks.Global.FieldCriterion.TsharpModuleFinite
import Foliation.AllRanks.Global.Assembly.TangentTransferFromStalk
import Foliation.AllRanks.Local.GoodLocus.LocalizedDerivationBasis
import Foliation.AllRanks.Local.Uniformization.NormalisationLocalisation

universe u

set_option linter.style.haveILetI false
set_option synthInstance.maxHeartbeats 400000

namespace Foliation.AllRanks.Global.EtaleSpreading

open Compat.Torification
open Statement.RationalCharts InvariantIdeals LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

section Stalk

variable (B : Subalgebra k E) (Q : Ideal B) [hQ : Q.IsPrime]

theorem derivation_mapsTo_locAt (θ : Derivation k E E) (hθ : ∀ c ∈ B, θ c ∈ B) : ∀ z ∈ localizationAt B Q, θ z ∈ localizationAt B Q := by
  intro z hz
  obtain ⟨a, b, hb, rfl⟩ := (Local.Slicing.mem_localizationAt_iff B Q hQ z).1 hz
  have hb0 : (b : E) ≠ 0 := Local.Slicing.coe_ne_zero_of_not_mem_prime B Q hQ hb
  rw [derivation_div θ _ _ hb0]
  have hbinv : ((b : E))⁻¹ ∈ localizationAt B Q := (Local.Slicing.mem_localizationAt_iff B Q hQ _).2 ⟨1, b, hb, by simp⟩
  have hB : ∀ c ∈ B, c ∈ localizationAt B Q := fun c hc => Local.Slicing.le_localizationAt B Q hQ hc
  refine sub_mem ?_ (mul_mem ?_ ?_)
  · rw [div_eq_mul_inv]; exact mul_mem (hB _ (hθ _ a.2)) hbinv
  · rw [div_eq_mul_inv]; exact mul_mem (hB _ a.2) hbinv
  · rw [div_eq_mul_inv]; exact mul_mem (hB _ (hθ _ b.2)) hbinv

theorem derivation_mapsTo_spanIn_locAt (θ : Derivation k E E) {P : Set E} (hPB : P ⊆ B) (hθ : ∀ c ∈ B, θ c ∈ B)
    (hθP : ∀ x ∈ B, x ∈ Desingularization.LogRegularModels.spanIn B P → θ x ∈ Desingularization.LogRegularModels.spanIn B P) :
    ∀ x ∈ localizationAt B Q, x ∈ Desingularization.LogRegularModels.spanIn (localizationAt B Q) P → θ x ∈ Desingularization.LogRegularModels.spanIn (localizationAt B Q) P := by
  intro x hxO hx
  clear hxO
  change x ∈ Submodule.span (localizationAt B Q) P at hx
  change θ x ∈ Submodule.span (localizationAt B Q) P
  induction hx using Submodule.span_induction with
  | mem y hy =>
    exact spanIn_mono_ring (Local.Slicing.le_localizationAt B Q hQ) (hθP y (hPB hy) (Submodule.subset_span hy))
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x hx' hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    refine add_mem (Submodule.smul_mem _ a hx) ?_
    have ha : θ (a : E) ∈ localizationAt B Q := derivation_mapsTo_locAt B Q θ hθ a a.2
    have := Submodule.smul_mem _ (⟨θ a, ha⟩ : localizationAt B Q) hx'
    rwa [Subalgebra.smul_def, smul_eq_mul, mul_comm] at this

theorem foliationLogDerivationExtensions_subset_locAt (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) {P : Set E}
    (hPB : P ⊆ B) : foliationLogDerivationExtensions K F B P ⊆ foliationLogDerivationExtensions K F (localizationAt B Q) P := by
  intro θ hθ
  rw [mem_foliationLogDerivationExtensions_iff] at hθ ⊢
  exact ⟨hθ.1, derivation_mapsTo_locAt B Q θ hθ.2.1, derivation_mapsTo_spanIn_locAt B Q θ hPB hθ.2.1 hθ.2.2⟩

theorem exists_mul_mem_spanIn_of_mem_spanIn_locAt {S : Set E} {z : E} (hz : z ∈ Desingularization.LogRegularModels.spanIn (localizationAt B Q) S) :
    ∃ s : B, s ∉ Q ∧ (s : E) * z ∈ Desingularization.LogRegularModels.spanIn B S := by
  have h1 : (1 : B) ∉ Q := fun h => hQ.ne_top ((Ideal.eq_top_iff_one _).2 h)
  change z ∈ Submodule.span (localizationAt B Q) S at hz
  induction hz using Submodule.span_induction with
  | mem y hy => exact ⟨1, h1, by rw [OneMemClass.coe_one, one_mul]; exact Submodule.subset_span hy⟩
  | zero => exact ⟨1, h1, by rw [mul_zero]; exact zero_mem (Submodule.span B S)⟩
  | add x y _ _ hx hy =>
    obtain ⟨s₁, hs₁, h₁⟩ := hx
    obtain ⟨s₂, hs₂, h₂⟩ := hy
    refine ⟨s₁ * s₂, fun h => (hQ.mem_or_mem h).elim hs₁ hs₂, ?_⟩
    have e : ((s₁ * s₂ : B) : E) * (x + y) = (s₂ : E) * ((s₁ : E) * x) + (s₁ : E) * ((s₂ : E) * y) := by
      push_cast; ring
    rw [e]
    have h1' : s₂ • ((s₁ : E) * x) ∈ Submodule.span B S := Submodule.smul_mem _ _ h₁
    have h2' : s₁ • ((s₂ : E) * y) ∈ Submodule.span B S := Submodule.smul_mem _ _ h₂
    exact add_mem h1' h2'
  | smul a x _ hx =>
    obtain ⟨s, hs, h⟩ := hx
    obtain ⟨a', b, hb, ha⟩ := (Local.Slicing.mem_localizationAt_iff B Q hQ _).1 a.2
    have hb0 : (b : E) ≠ 0 := Local.Slicing.coe_ne_zero_of_not_mem_prime B Q hQ hb
    refine ⟨b * s, fun h' => (hQ.mem_or_mem h').elim hb hs, ?_⟩
    have e : ((b * s : B) : E) * (a • x) = (a' : E) * ((s : E) * x) := by
      rw [Subalgebra.smul_def, smul_eq_mul, ha]; push_cast; field_simp
    rw [e]
    have := Submodule.smul_mem (Submodule.span B S) a' h
    rwa [Subalgebra.smul_def, smul_eq_mul] at this

theorem exists_mul_mem_of_mem_locAt {z : E} (hz : z ∈ localizationAt B Q) : ∃ s : B, s ∉ Q ∧ (s : E) * z ∈ B := by
  obtain ⟨a, b, hb, rfl⟩ := (Local.Slicing.mem_localizationAt_iff B Q hQ z).1 hz
  refine ⟨b, hb, ?_⟩
  rw [mul_div_cancel₀ _ (Local.Slicing.coe_ne_zero_of_not_mem_prime B Q hQ hb)]
  exact a.2

theorem exists_smul_mem_foliationLogDerivationExtensions_of_mem_locAt (K : IntermediateField k E) (F : Submodule K (Derivation k K K))
    (hfg : B.FG) {P : Set E} (hPB : P ⊆ B) {θ : Derivation k E E} (hθ : θ ∈ foliationLogDerivationExtensions K F (localizationAt B Q) P) :
    ∃ s : B, s ∉ Q ∧ (s : E) • θ ∈ foliationLogDerivationExtensions K F B P := by
  rw [mem_foliationLogDerivationExtensions_iff] at hθ
  obtain ⟨hF, hO, hOP⟩ := hθ
  have hBO : ∀ c ∈ B, c ∈ localizationAt B Q := fun c hc => Local.Slicing.le_localizationAt B Q hQ hc
  haveI : Algebra.FiniteType k B := (Subalgebra.fg_iff_finiteType B).1 hfg
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  obtain ⟨T, hT⟩ := hfg
  obtain ⟨T', hT'⟩ := (IsNoetherian.noetherian (boundaryIdeal B P) : (boundaryIdeal B P).FG)
  have h1 : ∀ t : T, ∃ s : B, s ∉ Q ∧ (s : E) * θ t ∈ B := fun t =>
    exists_mul_mem_of_mem_locAt B Q (hO _ (hBO _ (by rw [← hT]; exact Algebra.subset_adjoin t.2)))
  have h2 : ∀ t : T', ∃ s : B, s ∉ Q ∧ (s : E) * θ ((t : B) : E) ∈ Desingularization.LogRegularModels.spanIn B P := by
    intro t
    have htP : ((t : B) : E) ∈ Desingularization.LogRegularModels.spanIn B P := (mem_boundaryIdeal_iff B P hPB t).1 (hT'.le (Submodule.subset_span t.2))
    exact exists_mul_mem_spanIn_of_mem_spanIn_locAt B Q
      (hOP _ (hBO _ (t : B).2) (spanIn_mono_ring (Local.Slicing.le_localizationAt B Q hQ) htP))
  choose s₁ hs₁ h₁ using h1
  choose s₂ hs₂ h₂ using h2
  set s : B := (∏ t, s₁ t) * ∏ t, s₂ t with hs
  have hsQ : s ∉ Q := by
    have : s ∈ Q.primeCompl := mul_mem (prod_mem fun t _ => hs₁ t) (prod_mem fun t _ => hs₂ t)
    exact this
  have hd1 : ∀ t, ∃ r : B, s = s₁ t * r := fun t =>
    dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem s₁ (Finset.mem_univ t)) _
  have hd2 : ∀ t, ∃ r : B, s = s₂ t * r := fun t =>
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem s₂ (Finset.mem_univ t)) _
  have hsB' : ∀ c ∈ Algebra.adjoin k (T : Set E), (s : E) * θ c ∈ Algebra.adjoin k (T : Set E) := by
    intro c hc
    induction hc using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨r, hr⟩ := hd1 ⟨y, hy⟩
      have e : (s : E) * θ y = (r : E) * ((s₁ ⟨y, hy⟩ : E) * θ y) := by rw [hr]; push_cast; ring
      rw [e]
      have hrT : (r : E) ∈ Algebra.adjoin k (T : Set E) := by rw [hT]; exact r.2
      have h₁' : ((s₁ ⟨y, hy⟩ : E) * θ y) ∈ Algebra.adjoin k (T : Set E) := by rw [hT]; exact h₁ ⟨y, hy⟩
      exact mul_mem hrT h₁'
    | algebraMap c => rw [Derivation.map_algebraMap, mul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add, mul_add]; exact add_mem hx hy
    | mul x y hx' hy' hx hy =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add]
      have e1 : (s : E) * (x * θ y) = x * ((s : E) * θ y) := by ring
      have e2 : (s : E) * (y * θ x) = y * ((s : E) * θ x) := by ring
      rw [e1, e2]
      exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)
  have hsB : ∀ c ∈ B, (s : E) * θ c ∈ B := by
    intro c hc
    have := hsB' c (by rw [hT]; exact hc)
    rwa [hT] at this
  refine ⟨s, hsQ, ?_⟩
  rw [mem_foliationLogDerivationExtensions_iff]
  refine ⟨Submodule.smul_mem _ _ hF, fun c hc => by rw [Derivation.smul_apply, smul_eq_mul]; exact hsB c hc, ?_⟩
  intro x hx hxP
  rw [Derivation.smul_apply, smul_eq_mul]
  have hmem : (⟨x, hx⟩ : B) ∈ Submodule.span B (T' : Set B) := by
    rw [hT']; exact (mem_boundaryIdeal_iff B P hPB ⟨x, hx⟩).2 hxP
  suffices H : ∀ y : B, y ∈ Submodule.span B (T' : Set B) → (s : E) * θ y ∈ Desingularization.LogRegularModels.spanIn B P from H _ hmem
  intro y hy
  induction hy using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨r, hr⟩ := hd2 ⟨t, ht⟩
    have e : (s : E) * θ (t : E) = (r : E) * ((s₂ ⟨t, ht⟩ : E) * θ (t : E)) := by rw [hr]; push_cast; ring
    rw [e]
    have := Submodule.smul_mem (Submodule.span B P) r (h₂ ⟨t, ht⟩)
    rwa [Subalgebra.smul_def, smul_eq_mul] at this
  | zero => rw [ZeroMemClass.coe_zero, map_zero, mul_zero]; exact zero_mem (Submodule.span B P)
  | add x y _ _ hx hy => rw [Subalgebra.coe_add, map_add, mul_add]; exact add_mem hx hy
  | smul a y hy' hy =>
    have e0 : ((a • y : B) : E) = (a : E) * (y : E) := rfl
    rw [e0, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add]
    have e1 : (s : E) * ((a : E) * θ y) = (a : E) * ((s : E) * θ y) := by ring
    have e2 : (s : E) * ((y : E) * θ a) = ((s : E) * θ a) * (y : E) := by ring
    rw [e1, e2]
    refine add_mem ?_ ?_
    · have := Submodule.smul_mem (Submodule.span B P) a hy
      rwa [Subalgebra.smul_def, smul_eq_mul] at this
    · have hyP : (y : E) ∈ Desingularization.LogRegularModels.spanIn B P := (mem_boundaryIdeal_iff B P hPB y).1 (hT'.le hy')
      have := Submodule.smul_mem (Submodule.span B P) (⟨(s : E) * θ a, hsB a a.2⟩ : B) hyP
      rwa [Subalgebra.smul_def, smul_eq_mul] at this

end Stalk

section Loc

attribute [local instance] algebraLocAt algebraAway

variable (B : Subalgebra k E) (Q : Ideal B) [hQ : Q.IsPrime]

theorem isScalarTower_locAt_derivation : IsScalarTower B (localizationAt B Q) (Derivation k E E) :=
  ⟨fun c x θ => Derivation.ext fun a => by
    show ((c • x : localizationAt B Q) : E) * θ a = (c : E) * ((x : E) * θ a)
    rw [Algebra.smul_def, Subalgebra.coe_mul, algebraLocAt_coe, mul_assoc]⟩

attribute [local instance] isScalarTower_locAt_derivation

def tsharpLocalize (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) {P : Set E} (hPB : P ⊆ B) :
    logDerivationExtensionSubmodule K F B P →ₗ[B] logDerivationExtensionSubmodule K F (localizationAt B Q) P where
  toFun θ := ⟨θ.1, foliationLogDerivationExtensions_subset_locAt B Q K F hPB θ.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem isLocalizedModule_tsharpLocalize (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (hfg : B.FG)
    {P : Set E} (hPB : P ⊆ B) : IsLocalizedModule Q.primeCompl (tsharpLocalize B Q K F hPB) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s, hs⟩
    rw [Module.End.isUnit_iff]
    have hs0 : (s : E) ≠ 0 := Local.Slicing.coe_ne_zero_of_not_mem_prime B Q hQ hs
    have e : ∀ θ : Derivation k E E, s • θ = (s : E) • θ := fun θ => Derivation.ext fun _ => rfl
    constructor
    · intro a b h
      rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply] at h
      apply Subtype.ext
      have h' := congrArg Subtype.val h
      change s • a.1 = s • b.1 at h'
      rw [e, e] at h'
      exact smul_right_injective _ hs0 h'
    · rintro ⟨θ, hθ⟩
      have hinv : (s : E)⁻¹ ∈ localizationAt B Q := (Local.Slicing.mem_localizationAt_iff B Q hQ _).2 ⟨1, s, hs, by simp⟩
      refine ⟨(⟨(s : E)⁻¹, hinv⟩ : localizationAt B Q) • ⟨θ, hθ⟩, ?_⟩
      rw [Module.algebraMap_end_apply]
      apply Subtype.ext
      show s • ((s : E)⁻¹ • θ) = θ
      rw [e, smul_smul, mul_inv_cancel₀ hs0, one_smul]
  · rintro ⟨θ, hθ⟩
    obtain ⟨s, hs, hsθ⟩ := exists_smul_mem_foliationLogDerivationExtensions_of_mem_locAt B Q K F hfg hPB hθ
    refine ⟨(⟨(s : E) • θ, hsθ⟩, ⟨s, hs⟩), Subtype.ext ?_⟩
    show s • θ = (s : E) • θ
    exact Derivation.ext fun _ => rfl
  · intro a b h
    refine ⟨1, ?_⟩
    rw [one_smul, one_smul]
    have h' := congrArg Subtype.val h
    exact Subtype.ext h'

set_option maxHeartbeats 1000000 in

theorem exists_away_free_of_free_locAt [CharZero k] (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E)
    (F : Submodule K (Derivation k K K)) (hfg : B.FG) (hKB : K ≤ fractionFieldIn B) {P : Set E} (hPB : P ⊆ B)
    (hfree : Module.Free (localizationAt B Q) (foliationLogDerivations K F (localizationAt B Q) P)) :
    ∃ g : B, g ∉ Q ∧ Module.Free (awayIn B g) (foliationLogDerivations K F (awayIn B g) P) := by
  have hKO : K ≤ fractionFieldIn (localizationAt B Q) := hKB.trans (IntermediateField.adjoin_le_iff.2
    (fun x hx => IntermediateField.subset_adjoin k _ (Local.Slicing.le_localizationAt B Q hQ hx)))
  haveI : Module.Free (localizationAt B Q) (logDerivationExtensionSubmodule K F (localizationAt B Q) P) :=
    Module.Free.of_equiv (restrictLinearEquiv K hK F (localizationAt B Q) P hKO).symm
  haveI : Algebra.FiniteType k B := (Subalgebra.fg_iff_finiteType B).1 hfg
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  haveI : Module.Finite B (foliationLogDerivations K F B P) := FieldCriterion.tsharp_moduleFinite K F B hfg P
  haveI : Module.Finite B (logDerivationExtensionSubmodule K F B P) := Module.Finite.equiv (restrictLinearEquiv K hK F B P hKB).symm
  haveI : Module.FinitePresentation B (logDerivationExtensionSubmodule K F B P) := Module.finitePresentation_of_finite _ _
  haveI : IsLocalization Q.primeCompl (localizationAt B Q) := Local.Slicing.isLocalization_localizationAt B Q hQ
  haveI := isLocalizedModule_tsharpLocalize B Q K F hfg hPB
  obtain ⟨r, hr, hfr, -⟩ := Module.FinitePresentation.exists_free_localizedModule_powers Q.primeCompl
    (tsharpLocalize B Q K F hPB) (localizationAt B Q)
  have hr0 : (r : E) ≠ 0 := Local.Slicing.coe_ne_zero_of_not_mem_prime B Q hQ hr
  haveI := isLocalization_awayIn B r.2 hr0
  haveI := isLocalizedModule_tsharpInclusionAway K F B hfg r.2 hr0 hPB
  haveI : Module.Free (awayIn B r) (logDerivationExtensionSubmodule K F (awayIn B r) P) :=
    (Foliation.AllRanks.Global.LocalGoodness.free_localizedModule_away_iff (⟨(r : E), r.2⟩ : B) (awayIn B r) (logDerivationExtensionSubmodule K F (awayIn B r) P)
      (tsharpInclusionAway K F B r.2 hr0 hPB)).1 hfr
  exact ⟨r, hr, Module.Free.of_equiv (restrictLinearEquiv K hK F (awayIn B r) P (le_fractionFieldIn_awayIn K hKB r.2))⟩

set_option maxHeartbeats 1000000 in

theorem isStronglyGood_localizeDerivationModule_of_isStronglyGood_locAt (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (hfg : B.FG)
    {P : Set E} (hPB : P ⊆ B) [IsLocalRing (localizationAt B Q)] (h : IsStronglyGood (foliationLogDerivations K F (localizationAt B Q) P)) :
    IsStronglyGood (Statement.localizeDerivationModule (foliationLogDerivations K F B P) Q) := by
  set φ := (localizationEquivLocAt B Q).symm with hφ
  have hb : ∀ b : B, φ ⟨(b : E), Local.Slicing.le_localizationAt B Q hQ b.2⟩ = algebraMap B (Localization.AtPrime Q) b :=
    localizationEquivLocAt_symm_coe B Q
  have hb' : ∀ b : B, φ.symm (algebraMap B (Localization.AtPrime Q) b) =
      ⟨(b : E), Local.Slicing.le_localizationAt B Q hQ b.2⟩ := fun b => Subtype.ext (localizationEquivLocAt_algebraMap B Q b)
  refine Assembly.isStronglyGood_of_conjDerivation φ ?_ ?_ h
  · rintro δ ⟨⟨Θ, hΘF, hΘ⟩, hδP⟩
    have hΘT : Θ ∈ foliationLogDerivationExtensions K F (localizationAt B Q) P := (mem_foliationLogDerivationExtensions_iff K F _ P Θ).2
      ⟨hΘF, fun c hc => by rw [hΘ ⟨c, hc⟩]; exact (δ ⟨c, hc⟩).2,
        fun x hx hxP => by rw [hΘ ⟨x, hx⟩]; exact hδP ⟨x, hx⟩ hxP⟩
    obtain ⟨s, hs, hsT⟩ := exists_smul_mem_foliationLogDerivationExtensions_of_mem_locAt B Q K F hfg hPB hΘT
    obtain ⟨-, ρ, hρ, hρc⟩ := hsT
    have hu : IsUnit (algebraMap B (Localization.AtPrime Q) s) :=
      IsLocalization.map_units (Localization.AtPrime Q) (⟨s, hs⟩ : Q.primeCompl)
    have hs' : φ (algebraMap B (localizationAt B Q) s) = algebraMap B (Localization.AtPrime Q) s := hb s
    have hmem : Local.GoodLocus.conjDerivation φ (algebraMap B (localizationAt B Q) s • δ) ∈
        Statement.localizeDerivationModule (foliationLogDerivations K F B P) Q := by
      refine Submodule.subset_span ⟨ρ, hρ, fun b => ?_⟩
      rw [Local.GoodLocus.conjDerivation_apply, hb', Derivation.smul_apply, smul_eq_mul]
      have e : (algebraMap B (localizationAt B Q) s * δ ⟨(b : E), Local.Slicing.le_localizationAt B Q hQ b.2⟩ : localizationAt B Q) =
          ⟨((ρ b : B) : E), Local.Slicing.le_localizationAt B Q hQ (ρ b).2⟩ := by
        apply Subtype.ext
        have h1 := hρc b
        rw [Derivation.smul_apply, smul_eq_mul] at h1
        rw [Subalgebra.coe_mul, algebraLocAt_coe, ← h1, ← hΘ]
      rw [e, hb]
    rw [Local.GoodLocus.conjDerivation_smul, hs'] at hmem
    exact (Submodule.smul_mem_iff_of_isUnit _ hu).1 hmem
  · intro δ' hδ'
    induction hδ' using Submodule.span_induction with
    | mem θ' hθ' =>
      obtain ⟨θ, hθT, hθ'⟩ := hθ'
      obtain ⟨Θ, hΘF, hΘ⟩ := hθT.1
      have hΘT : Θ ∈ foliationLogDerivationExtensions K F B P := ⟨hΘF, θ, hθT, hΘ⟩
      obtain ⟨-, η, hη, hηc⟩ := foliationLogDerivationExtensions_subset_locAt B Q K F hPB hΘT
      have heq : θ' = Local.GoodLocus.conjDerivation φ η := by
        apply Local.GoodLocus.derivation_localization_ext Q
        intro b
        rw [hθ', Local.GoodLocus.conjDerivation_apply, hb', ← hb (θ b)]
        congr 1
        exact Subtype.ext ((hΘ b).symm.trans (hηc ⟨(b : E), Local.Slicing.le_localizationAt B Q hQ b.2⟩))
      rw [heq, Local.GoodLocus.conjDerivation_symm_conjDerivation]
      exact hη
    | zero => rw [Local.GoodLocus.conjDerivation_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [Local.GoodLocus.conjDerivation_add]; exact add_mem hx hy
    | smul a x _ hx => rw [Local.GoodLocus.conjDerivation_smul]; exact Submodule.smul_mem _ _ hx

end Loc

section Good

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K))

def IsGoodStalk (O : Subalgebra k E) (P : Set E) : Prop :=
  ∃ _ : IsRegularLocalRing O, Module.Free O (foliationLogDerivations K F O P) ∧ Module.Finite O (foliationLogDerivations K F O P) ∧
    IsStronglyGood (foliationLogDerivations K F O P)

theorem locAt_awayE_eq_locAt_comap (C : Subalgebra k E) {g : E} (hg : g ∈ C) (hg0 : g ≠ 0) (Q' : Ideal (awayIn C g)) :
    localizationAt (awayIn C g) Q' = localizationAt C (Q'.comap (Subalgebra.inclusion (KummerCharts.le_awayIn C g))) :=
  Local.Uniformization.locAt_eq_of_frac (KummerCharts.le_awayIn C g) (fun z hz => by
    obtain ⟨a, ha, n, rfl⟩ := KummerCharts.exists_eq_div_pow_of_mem_awayIn C g hg hg0 hz
    refine ⟨a, ha, g ^ n, pow_mem hg n, pow_ne_zero n hg0, ?_, rfl⟩
    rw [← inv_pow]; exact pow_mem (KummerCharts.inv_mem_awayIn C g) n) Q'

theorem exists_away_locallyGoodOn_of_isGoodStalk [CharZero k] (hK : Algebra.IsAlgebraic K E) (C : Subalgebra k E) (hfg : C.FG)
    (hKC : K ≤ fractionFieldIn C) {P : Set E} (hPC : P ⊆ C)
    (H : ∀ Q : Ideal C, Q.IsPrime → IsGoodStalk K F (localizationAt C Q) P) (Q₀ : Ideal C) (hQ₀ : Q₀.IsPrime) :
    ∃ h : C, h ∉ Q₀ ∧ LocallyGoodOn K F (awayIn C h) P := by
  haveI := hQ₀
  obtain ⟨hreg, hfree, -, -⟩ := H Q₀ hQ₀
  obtain ⟨g, hgQ, hgF⟩ := exists_away_free_of_free_locAt C Q₀ K hK F hfg hKC hPC hfree
  have hg0 : (g : E) ≠ 0 := Local.Slicing.coe_ne_zero_of_not_mem_prime C Q₀ hQ₀ hgQ
  have hfg' := LocalGoodness.awayIn_fg C hfg (g : E)
  have hPC' : P ⊆ awayIn C g := hPC.trans (KummerCharts.le_awayIn C _)
  have Hs : ∀ (Q : Ideal (awayIn C g)), Q.IsPrime → IsGoodStalk K F (localizationAt (awayIn C g) Q) P := by
    intro Q hQ
    rw [locAt_awayE_eq_locAt_comap C g.2 hg0 Q]
    exact H _ (Ideal.comap_isPrime _ _)
  refine ⟨g, hgQ, hgF, FieldCriterion.tsharp_moduleFinite K F _ hfg' P, fun Q hQ => ?_, fun Q hQ => ?_⟩
  · obtain ⟨hr, -⟩ := Hs Q hQ
    exact IsRegularLocalRing.of_ringEquiv (localizationEquivLocAt (awayIn C g) Q).symm.toRingEquiv
  · obtain ⟨hr, -, -, hsg⟩ := Hs Q hQ
    exact isStronglyGood_localizeDerivationModule_of_isStronglyGood_locAt (awayIn C g) Q K F hfg' hPC' hsg

end Good

end Foliation.AllRanks.Global.EtaleSpreading

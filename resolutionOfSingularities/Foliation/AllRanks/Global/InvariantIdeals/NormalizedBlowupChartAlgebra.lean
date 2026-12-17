import Foliation.AllRanks.Global.InvariantIdeals.NormalizedBlowupPreGoodSplit
import Foliation.AllRanks.Global.InvariantIdeals.FreeSubmoduleEquality
import Foliation.AllRanks.Global.InvariantIdeals.LocalizationAwayLemmas
import Foliation.AllRanks.Global.FieldCriterion.EtaleSubalgebraLocalization

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.InvariantIdeals

open Desingularization.LogRegularModels Compat.Torification
open Statement.RationalCharts

section Cosupp

variable {k E : Type u} [Field k] [Field E] [Algebra k E] {K : IntermediateField k E}

theorem mem_prime_of_mem_spanIn_locAt {B : Subalgebra k K} {p : Ideal B} (hp : p.IsPrime) {S : Set K}
    (hSp : ∀ s ∈ S, ∃ hs : s ∈ B, (⟨s, hs⟩ : B) ∈ p) {x : K} (hxB : x ∈ B)
    (hx : x ∈ spanIn (Desingularization.LogRegularModels.localizationAt B p) S) : (⟨x, hxB⟩ : B) ∈ p := by
  have h1 : (1 : B) ∉ p := fun h => hp.ne_top ((Ideal.eq_top_iff_one p).2 h)
  have key' : ∀ y, y ∈ Submodule.span (Desingularization.LogRegularModels.localizationAt B p) S → ∃ u : B, u ∉ p ∧ ∃ w : B, w ∈ p ∧ (u : K) * y = w := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨hyB, hyp⟩ := hSp y hy
      exact ⟨1, h1, ⟨y, hyB⟩, hyp, by simp⟩
    | zero => exact ⟨1, h1, 0, p.zero_mem, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨u₁, hu₁, w₁, hw₁, e₁⟩ := hy
      obtain ⟨u₂, hu₂, w₂, hw₂, e₂⟩ := hz
      refine ⟨u₁ * u₂, fun h => (hp.mem_or_mem h).elim hu₁ hu₂, u₂ * w₁ + u₁ * w₂,
        p.add_mem (p.mul_mem_left _ hw₁) (p.mul_mem_left _ hw₂), ?_⟩
      push_cast
      rw [← e₁, ← e₂]; ring
    | smul r y _ hy =>
      obtain ⟨u, hu, w, hw, e⟩ := hy
      obtain ⟨b₁, b₂, hb₂, hr⟩ := (mem_localizationAt_iff_div hp).1 r.2
      have hb₂0 : (b₂ : K) ≠ 0 := by
        intro h0
        apply hb₂
        have : b₂ = 0 := Subtype.ext h0
        rw [this]; exact p.zero_mem
      refine ⟨b₂ * u, fun h => (hp.mem_or_mem h).elim hb₂ hu, b₁ * w, p.mul_mem_left _ hw, ?_⟩
      rw [Subalgebra.smul_def, smul_eq_mul, hr]
      push_cast
      rw [← e]
      field_simp
  obtain ⟨u, hu, w, hw, e⟩ := key' x hx
  have e' : u * ⟨x, hxB⟩ = w := Subtype.ext (by simpa using e)
  rw [← e'] at hw
  exact (hp.mem_or_mem hw).resolve_left hu

theorem pow_mem_spanIn_of_isCosupportedIn {V : Model k K} {πW c : IdealSheaf k K} (hc : IsCoherentIdeal V c) (hcos : IsCosupportedIn V c πW) (N : EtaleNeighborhood K V) :
    ∀ f ∈ sectionsOnPiece K πW N.piece, ∃ n : ℕ, f ^ n ∈ spanIn N.etaleRing (sectionsOnPiece K c N.piece) := by
  classical
  rintro _ ⟨φ, hφB, hφ, rfl⟩
  obtain ⟨S, -, hSB, -, hS⟩ := hc N.piece N.isChart_piece N.spec_piece_subset
  set I : Ideal N.piece := Ideal.span {s : N.piece | (s : K) ∈ S} with hI
  have hrad : (⟨φ, hφB⟩ : N.piece) ∈ I.radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro p ⟨hIp, hp⟩
    by_contra hφp
    have hRs : Desingularization.LogRegularModels.localizationAt N.piece p ∈ spec N.piece := ⟨p, hp, rfl⟩
    obtain ⟨-, n, hn⟩ := hcos _ (N.spec_piece_subset hRs) (hφ _ hRs)
    rw [hS _ hRs] at hn
    have hn' : φ ^ n ∈ spanIn (Desingularization.LogRegularModels.localizationAt N.piece p) S := by
      simpa only [spanIn, Submodule.span_eq] using hn
    have hmem := mem_prime_of_mem_spanIn_locAt hp (fun s hs => ⟨hSB hs, hIp (Ideal.subset_span hs)⟩)
      (N.piece.pow_mem hφB n) hn'
    apply hφp
    have e : (⟨φ, hφB⟩ : N.piece) ^ n = ⟨φ ^ n, N.piece.pow_mem hφB n⟩ := rfl
    exact hp.mem_of_pow_mem n (e ▸ hmem)
  obtain ⟨n, hn⟩ := hrad
  refine ⟨n, ?_⟩
  have key : ∀ y ∈ I, ((y : K) : E) ∈ spanIn N.etaleRing (sectionsOnPiece K c N.piece) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span (mem_sectionsOnPiece_of_generators N c S hSB hS _ hy)
    | zero => simp [spanIn]
    | add y z _ _ hy hz =>
      have e : (((y + z : N.piece) : K) : E) = ((y : K) : E) + ((z : K) : E) := rfl
      rw [e]; exact (Submodule.span N.etaleRing (sectionsOnPiece K c N.piece)).add_mem hy hz
    | smul b y _ hy =>
      have e : (((b • y : N.piece) : K) : E) = (⟨((b : K) : E), coe_mem_etaleRing N b.2⟩ : N.etaleRing) • ((y : K) : E) := rfl
      rw [e]; exact (Submodule.span N.etaleRing (sectionsOnPiece K c N.piece)).smul_mem _ hy
  exact key _ hn

end Cosupp

section Chart

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem spanIn_subset_of_subset {A : Subalgebra k E} {I : Set E} (hI : I ⊆ A) : spanIn A I ⊆ A := by
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hI hy
  | zero => exact A.zero_mem
  | add y z _ _ hy hz => exact A.add_mem hy hz
  | smul r y _ hy => rw [Subalgebra.smul_def, smul_eq_mul]; exact A.mul_mem r.2 hy

theorem fractionFieldIn_le_of_le' {C D : Subalgebra k E} (h : C ≤ D) : fractionFieldIn C ≤ fractionFieldIn D :=
  IntermediateField.adjoin_le_iff.2 (fun _ hx => IntermediateField.subset_adjoin k _ (h hx))

theorem le_awayIn (C : Subalgebra k E) (f : E) : C ≤ awayIn C f :=
  fun _ hc => Algebra.subset_adjoin (Or.inl hc)

theorem inv_mem_awayIn (C : Subalgebra k E) (f : E) : f⁻¹ ∈ awayIn C f :=
  Algebra.subset_adjoin (Or.inr rfl)

theorem awayIn_mono' {C D : Subalgebra k E} (h : C ≤ D) (f : E) : awayIn C f ≤ awayIn D f :=
  Algebra.adjoin_mono (Set.union_subset_union_left _ h)

theorem awayIn_comm_le (C : Subalgebra k E) (x y : E) : awayIn (awayIn C x) y ≤ awayIn (awayIn C y) x := by
  apply Algebra.adjoin_le
  rintro z (hz | hz)
  · exact awayIn_mono' (le_awayIn C y) x hz
  · rw [Set.mem_singleton_iff] at hz
    subst hz
    exact le_awayIn _ x (inv_mem_awayIn C y)

theorem awayIn_comm (C : Subalgebra k E) (x y : E) : awayIn (awayIn C x) y = awayIn (awayIn C y) x :=
  le_antisymm (awayIn_comm_le C x y) (awayIn_comm_le C y x)

theorem blowupChart_mono {A A₁ : Subalgebra k E} (h : A ≤ A₁) (I : Set E) (a : E) :
    blowupChart A I a ≤ blowupChart A₁ I a :=
  Algebra.adjoin_mono (Set.union_subset_union_left _ h)

theorem isIntegral_of_mem_adjoin {B₁ : Subalgebra k E} {S : Set E} (h : ∀ s ∈ S, IsIntegral B₁ s) :
    ∀ y ∈ Algebra.adjoin k S, IsIntegral B₁ y := by
  have hle : Algebra.adjoin k S ≤ (integralClosure B₁ E).restrictScalars k :=
    Algebra.adjoin_le (fun s hs => h s hs)
  intro y hy
  exact hle hy

theorem fractionFieldIn_normalizedBlowupChart (A : Subalgebra k E) (I : Set E) (hI : I ⊆ A) (a : E) (ha : a ∈ spanIn A I) :
    fractionFieldIn (normalizedBlowupChart A I a) = fractionFieldIn A :=
  le_antisymm (fractionFieldIn_normalizationIn_le _ _) (fractionFieldIn_le_of_le' (le_normalizedBlowupChart A I hI a ha))

theorem normalizationIn_normalizedBlowupChart {A A₁ : Subalgebra k E} (hAA₁ : A ≤ A₁) (hint : ∀ x ∈ A₁, IsIntegral A x) (I : Set E)
    (hI : I ⊆ A) (a : E) (ha : a ∈ spanIn A I) : normalizationIn (normalizedBlowupChart A I a) (fractionFieldIn A₁) = normalizedBlowupChart A₁ I a := by
  have h1 : normalizationIn (normalizedBlowupChart A I a) (fractionFieldIn A₁) = normalizationIn (blowupChart A I a) (fractionFieldIn A₁) :=
    (normalizationIn_eq_of_isIntegral (fractionFieldIn A₁) (blowupChart_le_normalizedBlowupChart A I hI a ha) (fun y hy => isIntegral_of_mem_normalizationIn hy)).symm
  rw [h1]
  show normalizationIn (blowupChart A I a) (fractionFieldIn A₁) = normalizationIn (blowupChart A₁ I a) (fractionFieldIn A₁)
  apply normalizationIn_eq_of_isIntegral (fractionFieldIn A₁) (blowupChart_mono hAA₁ I a)
  intro y hy
  refine isIntegral_of_mem_adjoin (B₁ := blowupChart A I a) ?_ y hy
  rintro s (hs | ⟨x, hx, rfl⟩)
  · exact isIntegral_of_le_subalgebra (le_blowupChart A I a) (hint s hs)
  · have hm : x / a ∈ blowupChart A I a := Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)
    have := isIntegral_algebraMap (R := blowupChart A I a) (A := E) (x := (⟨x / a, hm⟩ : blowupChart A I a))
    simpa using this

theorem awayIn_normalizedBlowupChart_eq {A : Subalgebra k E} (hA : IsIntegrallyClosed A) {I : Set E} (hI : I ⊆ A) {a f : E}
    (ha : a ∈ spanIn A I) (ha0 : a ≠ 0) (hfA : f ∈ A) (hf0 : f ≠ 0) {n : ℕ} (hn : f ^ n ∈ spanIn A I) :
    awayIn (normalizedBlowupChart A I a) f = awayIn (awayIn A f) a := by
  have haA : a ∈ A := spanIn_subset_of_subset hI ha
  set D := awayIn (awayIn A f) a with hD
  have hAD : A ≤ D := (le_awayIn A f).trans (le_awayIn _ a)
  have hfD : f⁻¹ ∈ D := le_awayIn _ a (inv_mem_awayIn A f)
  have haD : a⁻¹ ∈ D := inv_mem_awayIn _ a
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro z (hz | hz)
    · have hblD : blowupChart A I a ≤ D := by
        apply Algebra.adjoin_le
        rintro w (hw | ⟨x, hx, rfl⟩)
        · exact hAD hw
        · show x / a ∈ D
          rw [div_eq_mul_inv]; exact D.mul_mem (hAD (hI hx)) haD
      have hDic : IsIntegrallyClosed D :=
        isIntegrallyClosed_awayIn (isIntegrallyClosed_awayIn hA hfA hf0) (le_awayIn A f haA) ha0
      have hzF : z ∈ fractionFieldIn D := fractionFieldIn_le_of_le' hAD (mem_field_of_mem_normalizationIn hz)
      exact mem_of_isIntegral_of_isIntegrallyClosed D hDic z hzF (isIntegral_of_le_subalgebra hblD (isIntegral_of_mem_normalizationIn hz))
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      exact hfD
  · apply Algebra.adjoin_le
    rintro z (hz | hz)
    · exact awayIn_mono' (le_normalizedBlowupChart A I hI a ha) f hz
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      have h1 : f ^ n / a ∈ normalizedBlowupChart A I a := by
        have := pow_div_mem_blowupChart A I a 1 (f ^ n) (by rw [pow_one]; exact hn)
        rw [pow_one] at this
        exact blowupChart_le_normalizedBlowupChart A I hI a ha this
      have e : a⁻¹ = f ^ n / a * (f⁻¹) ^ n := by
        rw [inv_pow, div_mul_eq_mul_div, mul_inv_cancel₀ (pow_ne_zero n hf0), one_div]
      rw [e]
      exact mul_mem (le_awayIn _ f h1) (pow_mem (inv_mem_awayIn _ f) n)

theorem normalizationIn_awayIn_normalizedBlowupChart {A A₁ : Subalgebra k E} (hAA₁ : A ≤ A₁) (hint : ∀ x ∈ A₁, IsIntegral A x) (I : Set E)
    (hI : I ⊆ A) (a : E) (ha : a ∈ spanIn A I) (g : E) (hg : g ∈ normalizedBlowupChart A I a) (hg0 : g ≠ 0) :
    normalizationIn (awayIn (normalizedBlowupChart A I a) g) (fractionFieldIn A₁) = awayIn (normalizedBlowupChart A₁ I a) g := by
  have hle : fractionFieldIn (normalizedBlowupChart A I a) ≤ fractionFieldIn A₁ := by
    rw [fractionFieldIn_normalizedBlowupChart A I hI a ha]; exact fractionFieldIn_le_of_le' hAA₁
  rw [normalizationIn_awayIn hle hg hg0, normalizationIn_normalizedBlowupChart hAA₁ hint I hI a ha]

theorem normalizedBlowupChart_mono {A A₁ : Subalgebra k E} (hAA₁ : A ≤ A₁) (hint : ∀ x ∈ A₁, IsIntegral A x) (I : Set E)
    (hI : I ⊆ A) (a : E) (ha : a ∈ spanIn A I) : normalizedBlowupChart A I a ≤ normalizedBlowupChart A₁ I a := by
  rw [← normalizationIn_normalizedBlowupChart hAA₁ hint I hI a ha]
  apply le_normalizationIn
  rw [fractionFieldIn_normalizedBlowupChart A I hI a ha]; exact fractionFieldIn_le_of_le' hAA₁

theorem isEtaleAwayFrom_awayIn_normalizedBlowupChart {A A₁ : Subalgebra k E} (hA : IsIntegrallyClosed A) (hA₁ : IsIntegrallyClosed A₁)
    (hAA₁ : A ≤ A₁) (P I : Set E) (hPA : P ⊆ A) (hI : I ⊆ A) (a : E) (ha : a ∈ spanIn A I) (ha0 : a ≠ 0)
    (g : E) (hg : g ∈ normalizedBlowupChart A I a) (hg0 : g ≠ 0) (hcos : ∀ f ∈ P, ∃ n : ℕ, f ^ n ∈ spanIn A I)
    (het : IsEtaleAwayFrom A A₁ P) :
    IsEtaleAwayFrom (awayIn (normalizedBlowupChart A I a) g) (awayIn (normalizedBlowupChart A₁ I a) g) P := by
  intro f hfP hf0
  obtain ⟨n, hn⟩ := hcos f hfP
  have hI₁ : I ⊆ A₁ := fun x hx => hAA₁ (hI hx)
  have ha₁ : a ∈ spanIn A₁ I := spanIn_mono_ring hAA₁ ha
  have hn₁ : f ^ n ∈ spanIn A₁ I := spanIn_mono_ring hAA₁ hn
  have haA : a ∈ A := spanIn_subset_of_subset hI ha
  rw [awayIn_comm (normalizedBlowupChart A I a) g f, awayIn_normalizedBlowupChart_eq hA hI ha ha0 (hPA hfP) hf0 hn,
    awayIn_comm (normalizedBlowupChart A₁ I a) g f, awayIn_normalizedBlowupChart_eq hA₁ hI₁ ha₁ ha0 (hAA₁ (hPA hfP)) hf0 hn₁]
  have h1 := het f hfP hf0
  have h2 := FieldCriterion.isEtaleOver_awayIn h1 (le_awayIn A f haA) ha0
  have hg' : g ∈ awayIn (awayIn A f) a := by
    rw [← awayIn_normalizedBlowupChart_eq hA hI ha ha0 (hPA hfP) hf0 hn]; exact le_awayIn _ f hg
  exact FieldCriterion.isEtaleOver_awayIn h2 hg' hg0

theorem isEtaleOver_awayIn_normalizedBlowupChart {A₁ : Subalgebra k E} (hA₁ : IsIntegrallyClosed A₁) (I : Set E) (hI₁ : I ⊆ A₁) (a : E)
    (ha₁ : a ∈ spanIn A₁ I) (ha0 : a ≠ 0) (g : E) (hg₁ : g ∈ normalizedBlowupChart A₁ I a) (hg0 : g ≠ 0) {f : E}
    (hfA₁ : f ∈ A₁) (hf0 : f ≠ 0) {n : ℕ} (hn₁ : f ^ n ∈ spanIn A₁ I) :
    IsEtaleOver (awayIn A₁ f) (awayIn (awayIn (normalizedBlowupChart A₁ I a) g) f) := by
  have haA : a ∈ A₁ := spanIn_subset_of_subset hI₁ ha₁
  rw [awayIn_comm (normalizedBlowupChart A₁ I a) g f, awayIn_normalizedBlowupChart_eq hA₁ hI₁ ha₁ ha0 hfA₁ hf0 hn₁]
  have hg' : g ∈ awayIn (awayIn A₁ f) a := by
    rw [← awayIn_normalizedBlowupChart_eq hA₁ hI₁ ha₁ ha0 hfA₁ hf0 hn₁]; exact le_awayIn _ f hg₁
  exact FieldCriterion.isEtaleOver_trans (FieldCriterion.isEtaleOver_awayIn_self _ (le_awayIn A₁ f haA) ha0)
    (FieldCriterion.isEtaleOver_awayIn_self _ hg' hg0)

end Chart

end Foliation.AllRanks.Global.InvariantIdeals

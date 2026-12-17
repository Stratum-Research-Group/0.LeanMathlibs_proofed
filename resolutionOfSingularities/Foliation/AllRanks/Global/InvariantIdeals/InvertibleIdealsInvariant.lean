import Foliation.AllRanks.Global.InvariantIdeals.ReesValuativeCriterionProof

universe u

set_option synthInstance.maxHeartbeats 400000

namespace Foliation.AllRanks.Global.InvariantIdeals

open Desingularization.LogRegularModels Compat.Torification

section Loc

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem inv_not_mem_localizationAt {S : Subalgebra k E} {Q : Ideal S} (hQ : Q.IsPrime) {u : S} (hu : u ∈ Q)
    (hu0 : (u : E) ≠ 0) : (u : E)⁻¹ ∉ localizationAt S Q := by
  intro hinv
  obtain ⟨c, b, hb, hcb⟩ := (mem_localizationAt_iff_div hQ).1 hinv
  apply hb
  have hb0 := coe_ne_zero_of_not_mem hb
  have e : (b : E) = u * c := by
    field_simp at hcb
    linear_combination hcb
  have : b = u * c := Subtype.ext (by rw [e]; rfl)
  rw [this]
  exact Q.mul_mem_right c hu

theorem localizationAt_comap_le_localizationAt {A S : Subalgebra k E} (h : A ≤ S) (Q : Ideal S) :
    localizationAt A (Q.comap (Subalgebra.inclusion h)) ≤ localizationAt S Q := by
  apply Algebra.adjoin_le
  rintro z (hz | ⟨b, hb, rfl⟩)
  · exact self_le_localizationAt S Q (h hz)
  · exact inv_mem_localizationAt_of_not_mem (⟨b, h b.2⟩ : S) hb

theorem localizationAt_integrallyClosed [Desingularization.PerfectBaseField k] (A : Subalgebra k E) (hnorm : ∀ x ∈ fractionFieldIn A, IsIntegral A x → x ∈ A)
    {q : Ideal A} (hq : q.IsPrime) : ∀ x ∈ fractionFieldIn A, IsIntegral (localizationAt A q) x → x ∈ localizationAt A q := by
  intro x hxF hx
  have hb := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  obtain ⟨p, hp, -, hEq, hloc⟩ := hb.atPrime (self_le_localizationAt A q) ⟨q, hq, rfl⟩
  letI : Algebra A (localizationAt A q) := (Subalgebra.inclusion (self_le_localizationAt A q)).toRingHom.toAlgebra
  haveI : IsScalarTower A (localizationAt A q) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI := hloc
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (M := p.primeCompl) x hx
  have hm' : IsIntegral A ((m : A) * x) := by
    have e : (m • x : E) = ((m : A) : E) * x := rfl
    rw [e] at hm; exact hm
  have hmA : ((m : A) : E) * x ∈ A := hnorm _ (mul_mem (mem_fractionFieldIn_of_mem A (m : A).2) hxF) hm'
  have hm0 : ((m : A) : E) ≠ 0 := coe_ne_zero_of_not_mem m.2
  have e : x = (((m : A) : E) * x) * ((m : A) : E)⁻¹ := by field_simp
  rw [e, hEq]
  exact (localizationAt A p).mul_mem (self_le_localizationAt A p hmA) (inv_mem_localizationAt_of_not_mem (m : A) m.2)

end Loc

section L7a

open Statement.CompleteModels
open Statement.RationalCharts

set_option maxHeartbeats 4000000 in

theorem invertible_invariant : InvertibleIdealInvariant.{u} := by
  intro k E _ _ _ _ _ _ K hK F W πW V c hset hpre hc hcos hinv
  classical
  refine ⟨hcos, fun R hR => ?_⟩
  obtain ⟨N, hL, A₁, hg⟩ := hpre R hR
  refine ⟨N, hL, A₁, hg, ?_⟩
  obtain ⟨hfg, hnorm⟩ := admissibleCover_fg_integrallyClosed (etaleNeighborhood_fg N) hg.1
  have hAA₁ : N.etaleRing ≤ A₁ := le_admissibleCover hg.1
  have hJA₁ : sectionsOnPiece K c N.piece ⊆ A₁ := fun x hx => hAA₁ (sectionsOnPiece_subset_etaleRing N c hx)
  have hPA₁ : sectionsOnPiece K πW N.piece ⊆ A₁ := fun x hx => hAA₁ (sectionsOnPiece_subset_etaleRing N πW hx)
  have hBA₁ : ∀ b ∈ N.piece, ((b : K) : E) ∈ A₁ := fun b hb => hAA₁ (coe_mem_etaleRing N hb)
  obtain ⟨S, -, hSB, hS0, hS⟩ := hc N.piece N.isChart_piece N.spec_piece_subset
  have hJ0 : ∃ x ∈ sectionsOnPiece K c N.piece, x ≠ 0 := by
    obtain ⟨f, hfS, hf0⟩ := hS0
    refine ⟨(f : E), mem_sectionsOnPiece_of_generators N c S hSB hS f hfS, ?_⟩
    intro h; exact hf0 (Subtype.ext h)
  have hVW : V ⊆ W := hset.2.2.2.1
  obtain ⟨Sπ, -, hSπB, hSπ0, hSπ⟩ := hset.2.1 N.piece N.isChart_piece (N.spec_piece_subset.trans hVW)
  have hKF : ∀ z : K, (z : E) ∈ fractionFieldIn A₁ := by
    intro z
    obtain ⟨a', ha', b', hb', -, hz⟩ := N.isChart_piece.2.1 z
    rw [hz, IntermediateField.coe_div]
    exact div_mem (mem_fractionFieldIn_of_mem A₁ (hBA₁ a' ha')) (mem_fractionFieldIn_of_mem A₁ (hBA₁ b' hb'))
  apply isIntegralClosureStable_of_subset_valuationLogDerivations reesValuativeCriterion_holds K F A₁ hfg hnorm _ _ hJA₁ hJ0
  intro μ hμ θ hθ
  obtain ⟨-, hθA₁, hθP⟩ := (mem_foliationLogDerivationExtensions_iff K F A₁ _ θ).1 hθ
  obtain ⟨hdiv, a, ha, ha0, Q, hQ, -, haQ, hO⟩ := hμ
  rw [localizationAt_ideal_eq_localizationAt hQ] at hO
  have hA₁N : A₁ ≤ normalizedBlowupChart A₁ (sectionsOnPiece K c N.piece) a := le_normalizedBlowupChart A₁ _ hJA₁ a ha
  set q₁ : Ideal A₁ := Q.comap (Subalgebra.inclusion hA₁N) with hq₁def
  have hq₁ : q₁.IsPrime := Ideal.comap_isPrime _ _
  have memO : ∀ x (hx : x ∈ fractionFieldIn A₁), 0 ≤ μ ⟨x, hx⟩ ↔ x ∈ Desingularization.LogRegularModels.localizationAt (normalizedBlowupChart A₁ (sectionsOnPiece K c N.piece) a) Q := by
    intro x hx
    constructor
    · intro h
      have h' : x ∈ valuationRingIn (fractionFieldIn A₁) μ := ⟨hx, h⟩
      rw [hO] at h'; exact h'
    · intro h
      have h' : x ∈ (Desingularization.LogRegularModels.localizationAt (normalizedBlowupChart A₁ (sectionsOnPiece K c N.piece) a) Q : Set E) := h
      rw [← hO] at h'
      obtain ⟨h'', hv⟩ := h'
      exact hv
  have hLO : Desingularization.LogRegularModels.localizationAt A₁ q₁ ≤ Desingularization.LogRegularModels.localizationAt (normalizedBlowupChart A₁ (sectionsOnPiece K c N.piece) a) Q := localizationAt_comap_le_localizationAt hA₁N Q

  let ιB : N.piece →+* A₁ :=
    { toFun := fun b => ⟨((b : K) : E), hBA₁ b b.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  set qB : Ideal N.piece := q₁.comap ιB with hqBdef
  have hqB : qB.IsPrime := Ideal.comap_isPrime _ _
  have hR₀B : Desingularization.LogRegularModels.localizationAt N.piece qB ∈ spec N.piece := ⟨qB, hqB, rfl⟩
  have hR₀V : Desingularization.LogRegularModels.localizationAt N.piece qB ∈ V := N.spec_piece_subset hR₀B
  have hR₀L : ∀ r ∈ Desingularization.LogRegularModels.localizationAt N.piece qB, ((r : K) : E) ∈ Desingularization.LogRegularModels.localizationAt A₁ q₁ := by
    intro r hr
    obtain ⟨b₁, b₂, hb₂, rfl⟩ := (mem_localizationAt_iff_div hqB).1 hr
    rw [IntermediateField.coe_div, div_eq_mul_inv]
    exact mul_mem (self_le_localizationAt A₁ q₁ (hBA₁ b₁ b₁.2)) (inv_mem_localizationAt_of_not_mem (ιB b₂) hb₂)
  obtain ⟨g, hg0, hcR₀⟩ := hinv _ hR₀V
  have hg0E : ((g : K) : E) ≠ 0 := fun h => hg0 (Subtype.ext h)

  have hJg : ∀ x ∈ sectionsOnPiece K c N.piece, x / (g : E) ∈ Desingularization.LogRegularModels.localizationAt A₁ q₁ := by
    rintro x ⟨φ, hφB, hφ, rfl⟩
    have h1 : φ ∈ spanIn (Desingularization.LogRegularModels.localizationAt N.piece qB) {g} := by rw [← hcR₀]; exact hφ _ hR₀B
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h1
    have e : ((φ : K) : E) / (g : E) = ((r : K) : E) := by
      rw [← hr]
      change (((r : K) * g : K) : E) / (g : E) = ((r : K) : E)
      rw [IntermediateField.coe_mul]; field_simp
    rw [e]; exact hR₀L r r.2

  have hgJ : (g : E) ∈ spanIn (Desingularization.LogRegularModels.localizationAt A₁ q₁) (sectionsOnPiece K c N.piece) := by
    have h1 : g ∈ c (Desingularization.LogRegularModels.localizationAt N.piece qB) := by rw [hcR₀]; exact Submodule.subset_span rfl
    rw [hS _ hR₀B] at h1
    exact coe_mem_spanIn_of_mem_spanIn (Desingularization.LogRegularModels.localizationAt N.piece qB) (Desingularization.LogRegularModels.localizationAt A₁ q₁) hR₀L S _ (mem_sectionsOnPiece_of_generators N c S hSB hS) g h1

  have hagen : ∀ z ∈ Submodule.span A₁ (sectionsOnPiece K c N.piece), z / (g : E) ∈ Desingularization.LogRegularModels.localizationAt A₁ q₁ := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx => exact hJg x hx
    | zero => rw [zero_div]; exact Subalgebra.zero_mem _
    | add x y _ _ hx hy => rw [add_div]; exact Subalgebra.add_mem _ hx hy
    | smul b z _ hz =>
      change ((b : E) * z) / (g : E) ∈ _
      rw [mul_div_assoc]; exact Subalgebra.mul_mem _ (self_le_localizationAt A₁ q₁ b.2) hz
  have hag : a / (g : E) ∈ Desingularization.LogRegularModels.localizationAt A₁ q₁ := hagen a ha

  have hgaOgen : ∀ z ∈ Submodule.span (Desingularization.LogRegularModels.localizationAt A₁ q₁) (sectionsOnPiece K c N.piece),
      z / a ∈ Desingularization.LogRegularModels.localizationAt (normalizedBlowupChart A₁ (sectionsOnPiece K c N.piece) a) Q := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      exact self_le_localizationAt _ Q (blowupChart_le_normalizedBlowupChart A₁ _ hJA₁ a ha
        (div_mem_blowupChart A₁ _ a (Submodule.subset_span hx)))
    | zero => rw [zero_div]; exact Subalgebra.zero_mem _
    | add x y _ _ hx hy => rw [add_div]; exact Subalgebra.add_mem _ hx hy
    | smul b z _ hz =>
      change ((b : E) * z) / a ∈ _
      rw [mul_div_assoc]; exact Subalgebra.mul_mem _ (hLO b.2) hz
  have hgaO : (g : E) / a ∈ Desingularization.LogRegularModels.localizationAt (normalizedBlowupChart A₁ (sectionsOnPiece K c N.piece) a) Q := hgaOgen _ hgJ

  have hga : (g : E) / a ∈ Desingularization.LogRegularModels.localizationAt A₁ q₁ := by
    obtain ⟨u, w, hw, huw⟩ := (mem_localizationAt_iff_div hq₁).1 hag
    have hw0 := coe_ne_zero_of_not_mem hw
    have hu0 : (u : E) ≠ 0 := by
      intro h
      rw [h, zero_div] at huw
      exact (div_ne_zero ha0 hg0E) huw
    have hu : u ∉ q₁ := by
      intro hu
      have hu' : Subalgebra.inclusion hA₁N u ∈ Q := hu
      apply inv_not_mem_localizationAt hQ hu' hu0
      have e : ((Subalgebra.inclusion hA₁N u : normalizedBlowupChart A₁ (sectionsOnPiece K c N.piece) a) : E)⁻¹ =
          (g : E) / a * (w : E)⁻¹ := by
        show (u : E)⁻¹ = (g : E) / a * (w : E)⁻¹
        have : (u : E) = a / (g : E) * w := by rw [huw]; field_simp
        rw [this]; field_simp
      rw [e]
      exact Subalgebra.mul_mem _ hgaO (hLO (inv_mem_localizationAt_of_not_mem w hw))
    have e : (g : E) / a = (w : E) * (u : E)⁻¹ := by
      rw [show (g : E) / a = (a / (g : E))⁻¹ by rw [inv_div], huw, inv_div, div_eq_mul_inv]
    rw [e]
    exact Subalgebra.mul_mem _ (self_le_localizationAt A₁ q₁ w.2) (inv_mem_localizationAt_of_not_mem u hu)

  have hblL : blowupChart A₁ (sectionsOnPiece K c N.piece) a ≤ Desingularization.LogRegularModels.localizationAt A₁ q₁ := by
    apply Algebra.adjoin_le
    rintro z (hz | ⟨x, hx, rfl⟩)
    · exact self_le_localizationAt A₁ q₁ hz
    · show x / a ∈ Desingularization.LogRegularModels.localizationAt A₁ q₁
      have e : x / a = x / (g : E) * ((g : E) / a) := by field_simp
      rw [e]; exact Subalgebra.mul_mem _ (hJg x hx) hga
  have hNL : normalizedBlowupChart A₁ (sectionsOnPiece K c N.piece) a ≤ Desingularization.LogRegularModels.localizationAt A₁ q₁ := by
    intro z hz
    exact localizationAt_integrallyClosed A₁ hnorm hq₁ z (mem_field_of_mem_normalizationIn hz)
      (isIntegral_mono_subalgebra hblL (isIntegral_of_mem_normalizationIn hz))

  have hOL : Desingularization.LogRegularModels.localizationAt (normalizedBlowupChart A₁ (sectionsOnPiece K c N.piece) a) Q ≤ Desingularization.LogRegularModels.localizationAt A₁ q₁ := by
    apply Algebra.adjoin_le
    rintro z (hz | ⟨s, hs, rfl⟩)
    · exact hNL hz
    · obtain ⟨u, w, hw, hsuw⟩ := (mem_localizationAt_iff_div hq₁).1 (hNL s.2)
      have hw0 := coe_ne_zero_of_not_mem hw
      have hs0 : (s : E) ≠ 0 := fun h => hs (by rw [show s = 0 from Subtype.ext h]; exact Q.zero_mem)
      have hu : u ∉ q₁ := by
        intro hu
        have hu' : Subalgebra.inclusion hA₁N u ∈ Q := hu
        have e : Subalgebra.inclusion hA₁N u = s * Subalgebra.inclusion hA₁N w := by
          apply Subtype.ext
          show (u : E) = (s : E) * (w : E)
          rw [hsuw]; field_simp
        rw [e] at hu'
        rcases hQ.mem_or_mem hu' with h | h
        · exact hs h
        · exact hw h
      have hu0 : (u : E) ≠ 0 := by
        intro h; apply hs0; rw [hsuw, h, zero_div]
      have e : (s : E)⁻¹ = (w : E) * (u : E)⁻¹ := by rw [hsuw]; field_simp
      rw [e]
      exact Subalgebra.mul_mem _ (self_le_localizationAt A₁ q₁ w.2) (inv_mem_localizationAt_of_not_mem u hu)
  have hθO : ∀ x ∈ Desingularization.LogRegularModels.localizationAt (normalizedBlowupChart A₁ (sectionsOnPiece K c N.piece) a) Q,
      θ x ∈ Desingularization.LogRegularModels.localizationAt (normalizedBlowupChart A₁ (sectionsOnPiece K c N.piece) a) Q := by
    intro x hx
    exact hLO (derivation_mem_localizationAt hq₁ θ hθA₁ x (hOL hx))

  have hDP : θ ∈ derivationsPreserving (fractionFieldIn A₁) := fun x hx => der_mem_fractionFieldIn A₁ θ hθA₁ hx
  set D := restrictDerivationFun (fractionFieldIn A₁) θ hDP with hDdef
  have hmulD : ∀ x y, D (x * y) = x * D y + y * D x := restrictDerivationFun_mul (fractionFieldIn A₁) θ hDP
  have hOD : ∀ x, 0 ≤ μ x → 0 ≤ μ (D x) := by
    intro x hx
    rw [memO x.1 x.2] at hx
    exact (memO _ (hDP x.1 x.2)).2 (hθO _ hx)
  have hnat : ∀ n : ℕ, 0 < n → μ (n : fractionFieldIn A₁) = 0 := by
    intro n hn
    have := hdiv.1 (n : k) (by exact_mod_cast hn.ne')
    simpa using this
  obtain ⟨s, hs⟩ := hdiv.2.1 1

  have haC : a ∈ A₁ := spanIn_sub A₁ hJA₁ ha
  have haF : a ∈ fractionFieldIn A₁ := mem_fractionFieldIn_of_mem A₁ haC
  have haN : a ∈ normalizedBlowupChart A₁ (sectionsOnPiece K c N.piece) a := hA₁N haC
  have hapos : 0 < μ ⟨a, haF⟩ := by
    have haO : 0 ≤ μ ⟨a, haF⟩ := (memO a haF).2 (self_le_localizationAt _ Q haN)
    rcases lt_or_eq_of_le haO with h | h
    · exact h
    · exfalso
      have haK0 : (⟨a, haF⟩ : fractionFieldIn A₁) ≠ 0 := fun h' => ha0 (congrArg Subtype.val h')
      have hinv' : 0 ≤ μ (⟨a, haF⟩ : fractionFieldIn A₁)⁻¹ := by rw [AddValuation.map_inv, ← h, neg_zero]
      have hainvF : a⁻¹ ∈ fractionFieldIn A₁ := inv_mem haF
      have : 0 ≤ μ ⟨a⁻¹, hainvF⟩ := hinv'
      rw [memO] at this
      exact inv_not_mem_localizationAt hQ (haQ ⟨a, haN⟩ rfl) ha0 this

  have hgF : (g : E) ∈ fractionFieldIn A₁ := hKF g
  have hgpos : 0 < μ ⟨(g : E), hgF⟩ := by
    have hgaF : (g : E) / a ∈ fractionFieldIn A₁ := div_mem hgF haF
    have h1 : 0 ≤ μ ⟨(g : E) / a, hgaF⟩ := (memO _ hgaF).2 hgaO
    have e : (⟨(g : E), hgF⟩ : fractionFieldIn A₁) = ⟨a, haF⟩ * ⟨(g : E) / a, hgaF⟩ := by
      apply Subtype.ext
      show (g : E) = a * ((g : E) / a)
      field_simp
    rw [e, AddValuation.map_mul]
    calc (0 : WithTop ℤ) < μ ⟨a, haF⟩ := hapos
      _ = μ ⟨a, haF⟩ + 0 := (add_zero _).symm
      _ ≤ μ ⟨a, haF⟩ + μ ⟨(g : E) / a, hgaF⟩ := add_le_add le_rfl h1

  have hPpos : ∀ p ∈ sectionsOnPiece K πW N.piece, ∀ hp : p ∈ fractionFieldIn A₁, p ≠ 0 → 0 < μ ⟨p, hp⟩ := by
    rintro p ⟨φ, hφB, hφ, rfl⟩ hp hp0
    obtain ⟨-, n, hn⟩ := hcos _ hR₀V (hφ _ hR₀B)
    have hn' : φ ^ n ∈ spanIn (Desingularization.LogRegularModels.localizationAt N.piece qB) {g} := by
      rw [hcR₀] at hn
      change φ ^ n ∈ Submodule.span (Desingularization.LogRegularModels.localizationAt N.piece qB) (Submodule.span (Desingularization.LogRegularModels.localizationAt N.piece qB) {g} : Set K) at hn
      rw [Submodule.span_eq] at hn
      exact hn
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hn'
    have hrF : ((r : K) : E) ∈ fractionFieldIn A₁ := hKF r
    have hr0 : 0 ≤ μ ⟨((r : K) : E), hrF⟩ := (memO _ hrF).2 (hLO (hR₀L r r.2))
    have e : (⟨((φ : K) : E), hp⟩ : fractionFieldIn A₁) ^ n = ⟨((r : K) : E), hrF⟩ * ⟨(g : E), hgF⟩ := by
      apply Subtype.ext
      have hr' : ((r : K) : K) * g = φ ^ n := hr
      have := congrArg (fun z : K => (z : E)) hr'
      simpa using this.symm
    have hpn : 0 < μ ((⟨((φ : K) : E), hp⟩ : fractionFieldIn A₁) ^ n) := by
      rw [e, AddValuation.map_mul]
      calc (0 : WithTop ℤ) < μ ⟨(g : E), hgF⟩ := hgpos
        _ = 0 + μ ⟨(g : E), hgF⟩ := (zero_add _).symm
        _ ≤ μ ⟨((r : K) : E), hrF⟩ + μ ⟨(g : E), hgF⟩ := add_le_add hr0 le_rfl
    by_contra hle
    push Not at hle
    rw [AddValuation.map_pow] at hpn
    have : n • μ ⟨((φ : K) : E), hp⟩ ≤ 0 := nsmul_nonpos hle n
    exact absurd hpn (not_lt.2 this)

  have hnn : ∀ p ∈ sectionsOnPiece K πW N.piece, ∀ hp : p ∈ fractionFieldIn A₁, 0 ≤ μ ⟨p, hp⟩ := fun p hpP hp =>
    (memO p hp).2 (hLO (self_le_localizationAt A₁ q₁ (hPA₁ hpP)))
  have hex : ∃ n : ℕ, ∃ f ∈ sectionsOnPiece K πW N.piece, ∃ hf : f ∈ fractionFieldIn A₁, f ≠ 0 ∧ μ ⟨f, hf⟩ = ((n : ℤ) : WithTop ℤ) := by
    obtain ⟨f, hfS, hf0⟩ := hSπ0
    have hfP := mem_sectionsOnPiece_of_generators N πW Sπ hSπB hSπ f hfS
    have hfF := hKF f
    have hfE0 : ((f : K) : E) ≠ 0 := fun h => hf0 (Subtype.ext h)
    have hfK0 : (⟨((f : K) : E), hfF⟩ : fractionFieldIn A₁) ≠ 0 := fun h => hfE0 (congrArg Subtype.val h)
    obtain ⟨m, hm⟩ := exists_val_eq_coe μ hfK0
    have hm0 : (0 : ℤ) ≤ m := by have := hnn _ hfP hfF; rw [hm] at this; exact_mod_cast this
    exact ⟨m.toNat, _, hfP, hfF, hfE0, by rw [hm, Int.toNat_of_nonneg hm0]⟩
  obtain ⟨f, hfP, hfF, hf0, hfv⟩ := Nat.find_spec hex
  have hmin : ∀ p ∈ sectionsOnPiece K πW N.piece, ∀ hp : p ∈ fractionFieldIn A₁, μ ⟨f, hfF⟩ ≤ μ ⟨p, hp⟩ := by
    intro p hpP hp
    by_cases hp0 : p = 0
    · have : (⟨p, hp⟩ : fractionFieldIn A₁) = 0 := Subtype.ext hp0
      rw [this, AddValuation.map_zero]; exact le_top
    have hpK0 : (⟨p, hp⟩ : fractionFieldIn A₁) ≠ 0 := fun h => hp0 (congrArg Subtype.val h)
    obtain ⟨m, hm⟩ := exists_val_eq_coe μ hpK0
    have hm0 : (0 : ℤ) ≤ m := by have := hnn p hpP hp; rw [hm] at this; exact_mod_cast this
    have hle : Nat.find hex ≤ m.toNat := Nat.find_min' hex ⟨p, hpP, hp, hp0, by rw [hm, Int.toNat_of_nonneg hm0]⟩
    rw [hfv, hm]
    have : ((Nat.find hex : ℕ) : ℤ) ≤ m := by have := Int.toNat_of_nonneg hm0; omega
    exact_mod_cast this
  have hfK0 : (⟨f, hfF⟩ : fractionFieldIn A₁) ≠ 0 := fun h => hf0 (congrArg Subtype.val h)
  have hfpos : 0 < μ ⟨f, hfF⟩ := hPpos f hfP hfF hf0

  have hdivf : ∀ z ∈ spanIn A₁ (sectionsOnPiece K πW N.piece), z / f ∈ Desingularization.LogRegularModels.localizationAt (normalizedBlowupChart A₁ (sectionsOnPiece K c N.piece) a) Q := by
    intro z hz
    change z ∈ Submodule.span A₁ (sectionsOnPiece K πW N.piece) at hz
    induction hz using Submodule.span_induction with
    | mem p hp =>
      have hpF := mem_fractionFieldIn_of_mem A₁ (hPA₁ hp)
      have h1 := valuation_div_nonneg_of_le μ hfK0 (hmin p hp hpF)
      have : (⟨p, hpF⟩ / ⟨f, hfF⟩ : fractionFieldIn A₁) = ⟨p / f, div_mem hpF hfF⟩ := Subtype.ext (by simp)
      rw [this] at h1
      exact (memO _ _).1 h1
    | zero => rw [zero_div]; exact Subalgebra.zero_mem _
    | add x y _ _ hx hy => rw [add_div]; exact Subalgebra.add_mem _ hx hy
    | smul b z _ hz =>
      change ((b : E) * z) / f ∈ _
      rw [mul_div_assoc]; exact Subalgebra.mul_mem _ (self_le_localizationAt _ Q (hA₁N b.2)) hz
  have hDf : 0 ≤ μ (D ⟨f, hfF⟩ / ⟨f, hfF⟩) := by
    have h1 := hdivf (θ f) (hθP f (hPA₁ hfP) (Submodule.subset_span hfP))
    have hF1 : θ f / f ∈ fractionFieldIn A₁ := div_mem (hDP f hfF) hfF
    have : (D ⟨f, hfF⟩ / ⟨f, hfF⟩ : fractionFieldIn A₁) = ⟨θ f / f, hF1⟩ := Subtype.ext (by simp [hDdef, restrictDerivationFun])
    rw [this]
    exact (memO _ hF1).2 h1
  have hDs := dlog_uniformizer_nonneg μ D hmulD hOD hnat s hs ⟨f, hfF⟩ hfK0 hfpos hDf
  have hm := map_maximalIdeal_of_dlog_uniformizer μ D hmulD hOD s hs hDs
  refine ⟨hDP, ?_, ?_⟩
  · rintro x ⟨hx, hv⟩
    refine ⟨hDP x hx, ?_⟩
    have := hOD ⟨x, hx⟩ hv
    simpa [hDdef, restrictDerivationFun] using this
  · rintro x ⟨hx, hv⟩
    refine ⟨hDP x hx, ?_⟩
    have := hm ⟨x, hx⟩ hv
    simpa [hDdef, restrictDerivationFun] using this

end L7a

end Foliation.AllRanks.Global.InvariantIdeals

import Desingularization.CompleteValuedFields.LeadingPositionOrder

open MvPowerSeries

namespace Desingularization.NonarchimedeanAnalysis.TateAlgebraDivision

variable {E : Type*} [NormedField E] {r s : ℕ}

def coeffAt (x : Fin s → MvPowerSeries (Fin r) E) (π : Fin s × (Fin r →₀ ℕ)) : E := coeff π.2 (x π.1)

def IsLeadingPosition (x : Fin s → MvPowerSeries (Fin r) E) (π : Fin s × (Fin r →₀ ℕ)) : Prop :=
  coeffAt x π ≠ 0 ∧ (∀ ρ, ‖coeffAt x ρ‖ ≤ ‖coeffAt x π‖) ∧ ∀ ρ, ‖coeffAt x ρ‖ = ‖coeffAt x π‖ → positionKey ρ ≤ positionKey π

def AllRestricted (x : Fin s → MvPowerSeries (Fin r) E) : Prop := ∀ i, IsRestricted (x i)

lemma finite_setOf_le_norm_coeffAt {x : Fin s → MvPowerSeries (Fin r) E} (hx : AllRestricted x) {δ : ℝ} (hδ : 0 < δ) :
    {ρ | δ ≤ ‖coeffAt x ρ‖}.Finite := by
  have : {ρ : Fin s × (Fin r →₀ ℕ) | δ ≤ ‖coeffAt x ρ‖} ⊆
      ⋃ i, (fun μ => (i, μ)) '' {μ | δ ≤ ‖coeff μ (x i)‖} := by
    intro ρ hρ; simp only [Set.mem_iUnion, Set.mem_image]; exact ⟨ρ.1, ρ.2, hρ, rfl⟩
  exact (Set.finite_iUnion fun i => (hx i δ hδ).image _).subset this

lemma exists_isLeadingPosition {x : Fin s → MvPowerSeries (Fin r) E} (hx : AllRestricted x) {ρ0} (h0 : coeffAt x ρ0 ≠ 0) :
    ∃ π, IsLeadingPosition x π := by
  classical
  have hδ : 0 < ‖coeffAt x ρ0‖ := norm_pos_iff.2 h0
  set S := (finite_setOf_le_norm_coeffAt hx hδ).toFinset with hSdef
  have hS : S.Nonempty := ⟨ρ0, by simp [S]⟩
  obtain ⟨ρ1, hρ1, hmax⟩ := S.exists_max_image (fun ρ => ‖coeffAt x ρ‖) hS
  set T := S.filter (fun ρ => ‖coeffAt x ρ‖ = ‖coeffAt x ρ1‖) with hTdef
  have hT : T.Nonempty := ⟨ρ1, by simp [T, hρ1]⟩
  obtain ⟨π, hπ, hmaxk⟩ := T.exists_max_image positionKey hT
  simp only [T, Finset.mem_filter] at hπ
  have h1 : ‖coeffAt x ρ0‖ ≤ ‖coeffAt x ρ1‖ := by simpa [S] using hρ1
  have hle : ∀ ρ, ‖coeffAt x ρ‖ ≤ ‖coeffAt x π‖ := by
    intro ρ
    rw [hπ.2]
    by_cases hρ : ρ ∈ S
    · exact hmax ρ hρ
    · have : ‖coeffAt x ρ‖ < ‖coeffAt x ρ0‖ := by simpa [S] using hρ
      linarith
  refine ⟨π, ?_, hle, ?_⟩
  · rw [← norm_pos_iff]; have := hle ρ0; linarith
  · intro ρ hρ
    apply hmaxk
    have hρS : ρ ∈ S := by
      simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; rw [hρ, hπ.2]; exact h1
    simp only [T, Finset.mem_filter]; exact ⟨hρS, hρ.trans hπ.2⟩

lemma isRestricted_C (a : E) : IsRestricted (C (σ := Fin r) a) := by
  intro ε hε
  refine (Set.finite_singleton (0 : Fin r →₀ ℕ)).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, coeff_C] at hI
  by_contra h
  rw [Set.mem_singleton_iff] at h
  rw [if_neg h, norm_zero] at hI; linarith

lemma exists_le_of_finite_lt_one (V : Set ℝ) (hV : V.Finite) (h : ∀ v ∈ V, v < 1) :
    ∃ ε : ℝ, 1 / 2 ≤ ε ∧ ε < 1 ∧ ∀ v ∈ V, v ≤ ε := by
  rcases V.eq_empty_or_nonempty with h0 | hne
  · exact ⟨1 / 2, le_rfl, by norm_num, by simp [h0]⟩
  · obtain ⟨a, ha, hmax⟩ := Set.exists_max_image V id hV hne
    exact ⟨max (1 / 2) a, le_max_left _ _, max_lt (by norm_num) (h a ha),
      fun v hv => (hmax v hv).trans (le_max_right _ _)⟩

structure IsRestrictedSubmodule (M : Set (Fin s → MvPowerSeries (Fin r) E)) : Prop where
  restr : ∀ x ∈ M, AllRestricted x
  add : ∀ x ∈ M, ∀ y ∈ M, x + y ∈ M
  smul : ∀ c : MvPowerSeries (Fin r) E, IsRestricted c → ∀ x ∈ M, c • x ∈ M

lemma exists_normalized_leading_basis {M : Set (Fin s → MvPowerSeries (Fin r) E)} (hM : IsRestrictedSubmodule M) :
    ∃ (B : Finset (Fin s × (Fin r →₀ ℕ)))
      (g : Fin s × (Fin r →₀ ℕ) → Fin s → MvPowerSeries (Fin r) E) (ε : ℝ),
      1 / 2 ≤ ε ∧ ε < 1 ∧ (∀ β ∈ B, g β ∈ M) ∧ (∀ β ∈ B, coeffAt (g β) β = 1) ∧
      (∀ β ∈ B, ∀ ρ, ‖coeffAt (g β) ρ‖ ≤ 1) ∧ (∀ β ∈ B, ∀ ρ, positionKey β < positionKey ρ → ‖coeffAt (g β) ρ‖ ≤ ε) ∧
      ∀ x ∈ M, ∀ π, IsLeadingPosition x π → ∃ β ∈ B, ∃ ν, π = (β.1, β.2 + ν) := by
  classical
  let D : Fin s → Set (Fin r →₀ ℕ) := fun i => {μ | ∃ x ∈ M, IsLeadingPosition x (i, μ)}
  let Mn : Fin s → Set (Fin r →₀ ℕ) := fun i => {μ | Minimal (· ∈ D i) μ}
  have hMn : ∀ i, (Mn i).Finite := fun i =>
    (setOfPred_minimal_antichain _).finite_of_partiallyWellOrderedOn
      (Set.isPWO_of_wellQuasiOrderedLE _)
  let Bs : Set (Fin s × (Fin r →₀ ℕ)) := ⋃ i, (fun μ => (i, μ)) '' Mn i
  have hBs : Bs.Finite := Set.finite_iUnion fun i => (hMn i).image _
  have hBD : ∀ β ∈ Bs, ∃ x ∈ M, IsLeadingPosition x β := by
    intro β hβ
    simp only [Bs, Set.mem_iUnion, Set.mem_image] at hβ
    obtain ⟨i, μ, hμ, rfl⟩ := hβ
    exact hμ.prop
  choose! G hGMem hGL using hBD
  let g : Fin s × (Fin r →₀ ℕ) → Fin s → MvPowerSeries (Fin r) E :=
    fun β => (C (σ := Fin r) (coeffAt (G β) β)⁻¹) • G β
  have hcf : ∀ β ρ, coeffAt (g β) ρ = (coeffAt (G β) β)⁻¹ * coeffAt (G β) ρ := fun β ρ => by
    simp [g, coeffAt, coeff_C_mul]
  have hgM : ∀ β ∈ Bs, g β ∈ M := fun β hβ => hM.smul _ (isRestricted_C _) _ (hGMem β hβ)
  have hg1 : ∀ β ∈ Bs, coeffAt (g β) β = 1 := fun β hβ => by
    rw [hcf]; exact inv_mul_cancel₀ (hGL β hβ).1
  have hgle : ∀ β ∈ Bs, ∀ ρ, ‖coeffAt (g β) ρ‖ ≤ 1 := fun β hβ ρ => by
    have ha := norm_pos_iff.2 (hGL β hβ).1
    rw [hcf, norm_mul, norm_inv, inv_mul_le_iff₀ ha, mul_one]
    exact (hGL β hβ).2.1 ρ
  have hglt : ∀ β ∈ Bs, ∀ ρ, positionKey β < positionKey ρ → ‖coeffAt (g β) ρ‖ < 1 := fun β hβ ρ hρ => by
    have ha := norm_pos_iff.2 (hGL β hβ).1
    rw [hcf, norm_mul, norm_inv, inv_mul_lt_iff₀ ha, mul_one]
    refine lt_of_le_of_ne ((hGL β hβ).2.1 ρ) fun heq => ?_
    exact absurd ((hGL β hβ).2.2 ρ heq) (not_le.2 hρ)
  let V : Set ℝ := ⋃ β ∈ Bs, (fun ρ => ‖coeffAt (g β) ρ‖) ''
    {ρ | 1 / 2 ≤ ‖coeffAt (g β) ρ‖ ∧ ‖coeffAt (g β) ρ‖ < 1}
  have hV : V.Finite := Set.Finite.biUnion hBs fun β hβ =>
    ((finite_setOf_le_norm_coeffAt (hM.restr _ (hgM β hβ)) (by norm_num : (0 : ℝ) < 1 / 2)).subset
      (t := {ρ | 1 / 2 ≤ ‖coeffAt (g β) ρ‖ ∧ ‖coeffAt (g β) ρ‖ < 1})
      fun _ h ↦ h.1).image _
  have hV1 : ∀ w ∈ V, w < 1 := by
    intro w hw
    simp only [V, Set.mem_iUnion, Set.mem_image] at hw
    obtain ⟨β, _, ρ, hρ, rfl⟩ := hw
    exact hρ.2
  obtain ⟨ε, hε1, hε2, hεV⟩ := exists_le_of_finite_lt_one V hV hV1
  refine ⟨hBs.toFinset, g, ε, hε1, hε2, fun β hβ => hgM β (by simpa using hβ),
    fun β hβ => hg1 β (by simpa using hβ), fun β hβ => hgle β (by simpa using hβ), ?_, ?_⟩
  · intro β hβ ρ hρ
    have hβ' : β ∈ Bs := by simpa using hβ
    by_cases h2 : 1 / 2 ≤ ‖coeffAt (g β) ρ‖
    · apply hεV
      simp only [V, Set.mem_iUnion, Set.mem_image]
      exact ⟨β, hβ', ρ, ⟨h2, hglt β hβ' ρ hρ⟩, rfl⟩
    · linarith
  · intro x hx π hπ
    have hD : π.2 ∈ D π.1 := ⟨x, hx, hπ⟩
    obtain ⟨b, hb, hmin⟩ := (Set.isPWO_of_wellQuasiOrderedLE (D π.1)).exists_le_minimal hD
    refine ⟨(π.1, b), ?_, π.2 - b, ?_⟩
    · simp only [Set.Finite.mem_toFinset, Bs, Set.mem_iUnion, Set.mem_image]
      exact ⟨π.1, b, hmin, rfl⟩
    · ext
      · rfl
      · simp [add_tsub_cancel_of_le hb]

end Desingularization.NonarchimedeanAnalysis.TateAlgebraDivision

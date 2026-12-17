import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.LogCoordinatesOfComapSubalgebra
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PolyhedralStrata
universe u

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_logCoordinates_isSemistable_of_isVertical (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (hF : Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g K)
    (R' : Subalgebra g.vE.integer K) (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R') (hP : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R')
    (hI : ∃ M : Submodule R' K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R') (hSS : Desingularization.SemistableReduction.LevelSubrings.IsSemistableAt L.formUniformizer (L.comapSubalgebra R')) :
    ∃ C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R' (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K R'), C.IsSemistable := by
  classical
  obtain ⟨C, hQ, hu⟩ := hSS
  have hSv := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.formUniformizer_mem_nonUnits_comapSubalgebra_of_isVertical L R' hV
  have hr0 : C.r ≠ 0 := by
    intro h0
    apply hSv.2
    have : (∏ i, (C.e i : L.formField)) = 1 := by
      haveI : IsEmpty (Fin C.r) := by rw [h0]; infer_instance
      simp
    rw [this, inv_one, mul_one] at hu; exact hu
  obtain ⟨ρ, hρ⟩ : ∃ ρ, C.r = ρ + 1 := ⟨C.r - 1, by omega⟩
  let c : Fin C.r ≃ Fin (ρ + 1) := finCongr hρ
  let Ψ₀ : (Fin (ρ + 1) → ℤ) ≃+ (Fin (ρ + 1) → ℤ) :=
    { toFun := fun b i => if i = Fin.last ρ then b (Fin.last ρ) else b i + b (Fin.last ρ)
      invFun := fun a i => if i = Fin.last ρ then a (Fin.last ρ) else a i - a (Fin.last ρ)
      left_inv := by intro b; funext i; by_cases h : i = Fin.last ρ <;> simp [h]
      right_inv := by intro a; funext i; by_cases h : i = Fin.last ρ <;> simp [h]
      map_add' := by
        intro a b; funext i
        by_cases h : i = Fin.last ρ
        · simp [h]
        · simp only [h, if_false, Pi.add_apply]; ring }
  have hΨ₀ : ∀ b i, Ψ₀ b i = if i = Fin.last ρ then b (Fin.last ρ) else b i + b (Fin.last ρ) :=
    fun _ _ => rfl
  let Ψ : (Fin (ρ + 1) → ℤ) ≃+ (Fin C.r → ℤ) :=
    Ψ₀.trans (LinearEquiv.funCongrLeft ℤ ℤ c).toAddEquiv
  have hΨ : ∀ b j, Ψ b j = Ψ₀ b (c j) := fun b j => rfl
  let τ' : Fin (ρ + 1) → Fin ρ → ℤ := fun s i => if s = Fin.castSucc i then 1 else 0
  have hτl : ∀ i, τ' (Fin.last ρ) i = 0 := fun i => if_neg (Fin.castSucc_ne_last i).symm
  have hτc : ∀ i₀ i, τ' (Fin.castSucc i₀) i = if i = i₀ then 1 else 0 := fun i₀ i => by
    by_cases h : i = i₀
    · subst h; simp [τ']
    · have : Fin.castSucc i₀ ≠ Fin.castSucc i := fun h' => h (Fin.castSucc_injective _ h').symm
      simp [τ', h, this]
  have hlev : ∀ s b, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ' s b = Ψ₀ b s := by
    intro s b
    refine Fin.lastCases ?_ (fun i₀ => ?_) s
    · simp [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm, hτl, hΨ₀]
    · rw [hΨ₀, if_neg (Fin.castSucc_ne_last i₀)]
      simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm, hτc]
      rw [Finset.sum_eq_single i₀ (fun i _ hi => by simp [hi])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp; ring
  have hΨQ : ∀ a, a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ' ↔ Ψ a ∈ C.Q := by
    intro a
    rw [hQ, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_levelMonoid_iff]
    constructor
    · intro h j; rw [hΨ, ← hlev]; exact h _
    · intro h s
      have := h (c.symm s)
      rw [hΨ, Equiv.apply_symm_apply, ← hlev] at this; exact this
  have hone : Ψ (Pi.single (Fin.last ρ) 1) = fun _ => 1 := by
    funext j
    rw [hΨ, hΨ₀]
    by_cases h : c j = Fin.last ρ
    · simp [h]
    · simp [h]
  have hu' : Desingularization.LogRegularModels.IsUnitIn (L.comapSubalgebra R')
      (L.formUniformizer / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e (Ψ (Pi.single (Fin.last ρ) 1))) := by
    rw [hone]
    have : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e (fun _ => 1) = ∏ i, (C.e i : L.formField) := by
      unfold Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial; simp
    rw [this, div_eq_mul_inv]; exact hu
  obtain ⟨Co, hr, hCo⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_logCoordinates_of_logCoordinates_comapSubalgebra p L hF R' hV hP hI C (Fin.last ρ) Ψ τ' hu' hΨQ
  refine ⟨Co, Or.inr ⟨L.ϖ, L.ne, L.lt, fun q => ?_⟩⟩
  have hpl : ∏ i : Fin ρ, (L.ϖ ^ τ' (Fin.last ρ) i) ^ q.2 (Fin.cast hr.symm i) = 1 :=
    Finset.prod_eq_one fun i _ => by rw [hτl, zpow_zero, one_zpow]
  have hpc : ∀ i₀ : Fin ρ, ∏ i : Fin ρ, (L.ϖ ^ τ' (Fin.castSucc i₀) i) ^ q.2 (Fin.cast hr.symm i) =
      L.ϖ ^ q.2 (Fin.cast hr.symm i₀) := fun i₀ => by
    rw [Finset.prod_eq_single i₀ (fun i _ hi => by rw [hτc, if_neg hi, zpow_zero, one_zpow])
      (fun h => absurd (Finset.mem_univ _) h), hτc, if_pos rfl, zpow_one]
  rw [hCo q]
  constructor
  · intro h
    refine ⟨?_, fun i => ?_⟩
    · have := h (Fin.last ρ); rwa [hpl, mul_one] at this
    · have := h (Fin.castSucc (Fin.cast hr i))
      rw [hpc] at this
      simpa using this
  · rintro ⟨h0, h1⟩ s
    refine Fin.lastCases ?_ (fun i₀ => ?_) s
    · rw [hpl, mul_one]; exact h0
    · rw [hpc]; exact h1 _
end

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

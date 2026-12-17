import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.LogCoordinatesOfSpan
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.LevelFormHom
import Desingularization.SemistableReduction.LevelModels.RationalCones.OrthantSemistable
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.LogChartProperties
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra
universe u

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem isUnitIn_zpow {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Subalgebra k K} {x : K} (hx : Desingularization.LogRegularModels.IsUnitIn S x) (n : ℤ) : Desingularization.LogRegularModels.IsUnitIn S (x ^ n) := by
  have hp : ∀ (y : K), Desingularization.LogRegularModels.IsUnitIn S y → ∀ k : ℕ, Desingularization.LogRegularModels.IsUnitIn S (y ^ k) := fun y hy k =>
    ⟨S.pow_mem hy.1 k, pow_ne_zero k hy.2.1, by rw [← inv_pow]; exact S.pow_mem hy.2.2 k⟩
  cases n with
  | ofNat k => simpa using hp x hx k
  | negSucc k =>
    rw [zpow_negSucc, ← inv_pow]
    exact hp _ ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩ _

theorem hasLogCoordinates_of_isEtaleLogChart (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (hF : Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g K)
    {r m c d : ℕ} (e : Fin r → Kˣ) (he : ∀ i, (e i : K) ∈ Set.range L.incl) (τ : Fin m → Fin r → ℤ)
    (π₀ : Desingularization.LogRegularModels.IdealSheaf kk L.formField) (A : Subalgebra kk L.formField) (y : Fin c → L.formField) (W : Fin d → L.formField) (a₀ : Fin (r + 1) → ℤ)
    (hLC : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart π₀ A (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L e he) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ) y W a₀)
    (R' : Subalgebra g.vE.integer K) (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R') (hP : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R')
    (hI : ∃ M : Submodule R' K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R') (hS : L.comapSubalgebra R' ∈ Desingularization.LogRegularModels.spec A) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HasLogCoordinatesAtLevel L R' := by
  classical
  have hB := Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.chartSpectrumProperties kk p
  have hAS : A ≤ L.comapSubalgebra R' := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts.le_of_mem_spec hB hS
  have hSv := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.formUniformizer_mem_nonUnits_comapSubalgebra_of_isVertical L R' hV
  obtain ⟨C, φ, hφs, hCQ, hφ0, hφu, -⟩ := Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.logChartPointHasLogCoord kk p L.formField π₀ A _ _ _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L e he) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ) y W a₀ hLC _ hS
  have hUnitMonomialExpMemFaceGroup := Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.unitMonomialExponentMemUnitFaceGroup kk p L.formField π₀ A _ _ _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L e he) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ) y W a₀ hLC _ hS
  have hmQ : ∀ a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ, Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L e he) a ∈ L.comapSubalgebra R' := fun a ha => by
    obtain ⟨hPA, -⟩ := hLC.2.2.2.2.1
    exact hAS (hPA (Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, ha, rfl⟩))))
  have hmε : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L e he) (Pi.single (Fin.last r) 1) = L.formUniformizer := by
    have h1 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates_prod_zpow_single_last L e he 1
    rw [one_smul, pow_one] at h1
    exact h1
  obtain ⟨⟨s0⟩, ρ, Ψ, τ', hΨε, hΨQ⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_levelMonoid_map_addEquiv τ φ hφs
    (fun a ha => by
      have h1 := hφu a
      rw [ha] at h1
      have h2 : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e 0 = 1 := by simp [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial]
      rw [h2, div_one] at h1
      have hsub : {b | b ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ ∧ Desingularization.LogRegularModels.IsUnitIn (L.comapSubalgebra R') (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L e he) b)} ⊆ {b | b ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ ∧ φ b = 0} :=
        fun b hb => ⟨hb.1, (hφ0 b hb.1).2 hb.2⟩
      exact AddSubgroup.closure_mono hsub (hUnitMonomialExpMemFaceGroup a h1))
    (by
      rintro ⟨a, ha, ha0, hae⟩
      have h1 : Desingularization.LogRegularModels.IsUnitIn (L.comapSubalgebra R') (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L e he) a) := (hφ0 a ha).1 ha0
      have h2 : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L e he) a = L.formUniformizer * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L e he) (a - Pi.single (Fin.last r) 1) := by
        rw [← hmε, ← Desingularization.SemistableReduction.LevelSubrings.laurentMonomial_add_eq_mul]; congr 1; abel
      rw [h2] at h1
      exact hSv.2 (Desingularization.SemistableReduction.LevelSubrings.isUnitIn_of_mul_left hSv.1 (hmQ _ hae) h1))
  let E' : Fin (ρ + 1) → L.formFieldˣ := fun j => Desingularization.SemistableReduction.LevelSubrings.monomialUnit C.e (Ψ (Pi.single j 1))
  have hE' : ∀ a, Desingularization.SemistableReduction.LevelSubrings.monomialUnit E' a = Desingularization.SemistableReduction.LevelSubrings.monomialUnit C.e (Ψ a) := fun a => Desingularization.SemistableReduction.LevelSubrings.monomialUnit_comp_addMonoidHom C.e Ψ.toAddMonoidHom a
  let e₁ : Fin ρ → Kˣ := fun i => Units.map L.incl.toMonoidHom (E' (Fin.castSucc i))
  have he₁ : ∀ i, (e₁ i : K) ∈ Set.range L.incl := fun i => ⟨E' (Fin.castSucc i), rfl⟩
  have hcs : ∀ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L e₁ he₁ (Fin.castSucc i) = E' (Fin.castSucc i) := fun i => by
    apply Units.ext
    apply L.incl.injective
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_levelCoordinates_castSucc]; rfl
  let pU : L.formFieldˣ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L e₁ he₁ (Fin.last ρ)
  have hpU : (pU : L.formField) = L.formUniformizer := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates_last L e₁ he₁
  let uU : L.formFieldˣ := pU * (E' (Fin.last ρ))⁻¹
  have huU : Desingularization.LogRegularModels.IsUnitIn (L.comapSubalgebra R') (uU : L.formField) := by
    have h1 := hφu (Pi.single (Fin.last r) 1)
    rw [hmε, ← hΨε] at h1
    have h2 : (uU : L.formField) = L.formUniformizer / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e (Ψ (Pi.single (Fin.last ρ) 1)) := by
      simp only [uU, Units.val_mul, Units.val_inv_eq_inv_val, hpU, div_eq_mul_inv]; rfl
    rw [h2]; exact h1
  have hmo : ∀ a : Fin (ρ + 1) → ℤ, ((∏ j, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L e₁ he₁ j ^ a j : L.formFieldˣ) : L.formField) =
      Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e (Ψ a) * (uU : L.formField) ^ a (Fin.last ρ) := by
    intro a
    have h1 : (∏ j, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L e₁ he₁ j ^ a j : L.formFieldˣ) = Desingularization.SemistableReduction.LevelSubrings.monomialUnit E' a * uU ^ a (Fin.last ρ) := by
      unfold Desingularization.SemistableReduction.LevelSubrings.monomialUnit
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      simp only [hcs]
      have h3 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L e₁ he₁ (Fin.last ρ) = E' (Fin.last ρ) * uU := by
        simp only [uU, pU]; rw [mul_comm, inv_mul_cancel_right]
      rw [h3, mul_zpow, mul_assoc]
    rw [h1, hE', Units.val_mul, Units.val_zpow_eq_zpow_val]; rfl
  have hr : C.r = ρ + 1 := by
    have := (Ψ.toIntLinearEquiv).finrank_eq
    simpa using this.symm
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.hasLogCoordinates_of_nonUnits_eq_spanIn p L R' hF hV hP hI s0 e₁ he₁ τ' C.y C.W ?_ C.res C.sep (by rw [C.dim, hr])
  rw [C.maxl]
  unfold Desingularization.LogRegularModels.spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro f (⟨b, hb, hb0, rfl⟩ | ⟨i, rfl⟩)
    · have hbQ : Ψ (Ψ.symm b) ∈ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ).map φ := by rw [AddEquiv.apply_symm_apply, ← hCQ]; exact hb
      have ha := (hΨQ _).2 hbQ
      have ha0 : Ψ.symm b ≠ 0 := fun h => hb0 (by rw [← Ψ.apply_symm_apply b, h, map_zero])
      have h1 := hmo (Ψ.symm b)
      rw [AddEquiv.apply_symm_apply] at h1
      have hu := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_zpow huU ((Ψ.symm b) (Fin.last ρ))
      have h2 : ((∏ i, C.e i ^ b i : L.formFieldˣ) : L.formField) = (⟨_, hu.2.2⟩ : L.comapSubalgebra R') •
          ((∏ j, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L e₁ he₁ j ^ (Ψ.symm b) j : L.formFieldˣ) : L.formField) := by
        rw [Subalgebra.smul_def, smul_eq_mul, h1]
        have : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e b = ((∏ i, C.e i ^ b i : L.formFieldˣ) : L.formField) := rfl
        rw [this, mul_comm, mul_assoc, mul_inv_cancel₀ hu.2.1, mul_one]
      rw [SetLike.mem_coe, h2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨_, ha, ha0, rfl⟩))
    · exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro f (⟨a, ha, ha0, rfl⟩ | ⟨i, rfl⟩)
    · have hbQ : Ψ a ∈ C.Q := by rw [hCQ]; exact (hΨQ a).1 ha
      have hb0 : Ψ a ≠ 0 := fun h => ha0 (Ψ.injective (by rw [h, map_zero]))
      have hu := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_zpow huU (a (Fin.last ρ))
      have h2 : ((∏ j, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L e₁ he₁ j ^ a j : L.formFieldˣ) : L.formField) = (⟨_, hu.1⟩ : L.comapSubalgebra R') • Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e (Ψ a) := by
        rw [Subalgebra.smul_def, smul_eq_mul, hmo a, mul_comm]
      rw [SetLike.mem_coe, h2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨_, hbQ, hb0, rfl⟩))
    · exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
end

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem eq_of_eqOn_of_derivation_eq_zero {σ : Type} (S : Set K) (ψ τ : K →ₐ[k] MvPowerSeries σ K)
    (hψ : ∀ f, constantCoeff (ψ f) = f) (hτ : ∀ f, constantCoeff (τ f) = f)
    (hS : ∀ s ∈ S, ψ s = τ s)
    (hD : ∀ D : Derivation k K K, (∀ s ∈ S, D s = 0) → D = 0) : ψ = τ := by
  classical
  have key : ∀ n : ℕ, ∀ d : σ →₀ ℕ, d.degree = n → ∀ f, coeff d (ψ f) = coeff d (τ f) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro d hd
    by_cases h0 : d = 0
    · intro f; subst h0; simp only [coeff_zero_eq_constantCoeff_apply, hψ, hτ]
    have hlow : ∀ a b : σ →₀ ℕ, a + b = d → b ≠ 0 → ∀ f, coeff a (ψ f) = coeff a (τ f) := by
      intro a b hab hb f
      refine ih a.degree ?_ a rfl f
      rw [← hd, ← hab, map_add]
      have : b.degree ≠ 0 := fun h => hb ((Finsupp.degree_eq_zero_iff b).1 h)
      omega
    let D : Derivation k K K :=
      { toFun := fun f => coeff d (ψ f) - coeff d (τ f)
        map_add' := by intro f g; simp only [map_add]; ring
        map_smul' := by
          intro c f
          simp only [map_smul, RingHom.id_apply, smul_sub, LinearMap.map_smul_of_tower]
        map_one_eq_zero' := by simp [coeff_one, h0]
        leibniz' := by
          intro f g
          simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, coeff_mul, smul_eq_mul]
          rw [← Finset.sum_sub_distrib]
          have hdd : ((0 : σ →₀ ℕ), d) ≠ (d, 0) := by
            intro h; exact h0 (congrArg Prod.fst h).symm
          rw [Finset.sum_congr rfl (g := fun p => (if p = ((0 : σ →₀ ℕ), d) then f * (coeff d (ψ g) - coeff d (τ g)) else 0)
            + (if p = (d, (0 : σ →₀ ℕ)) then g * (coeff d (ψ f) - coeff d (τ f)) else 0))]
          · rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
            simp [Finset.HasAntidiagonal.mem_antidiagonal]
          · rintro ⟨a, b⟩ hp
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
            by_cases ha : a = 0
            · subst ha
              simp only [zero_add] at hp; subst hp
              simp only [if_pos, if_neg hdd, coeff_zero_eq_constantCoeff_apply, hψ, hτ]
              simp; ring
            by_cases hb : b = 0
            · subst hb
              simp only [add_zero] at hp; subst hp
              simp [coeff_zero_eq_constantCoeff_apply, hψ, hτ, ha]; ring
            have e1 := hlow a b hp hb f
            have e2 := hlow b a (by rw [add_comm]; exact hp) ha g
            have n1 : (a, b) ≠ ((0 : σ →₀ ℕ), d) := fun h => ha (congrArg Prod.fst h)
            have n2 : (a, b) ≠ (d, (0 : σ →₀ ℕ)) := fun h => hb (congrArg Prod.snd h)
            rw [if_neg n1, if_neg n2, e1, e2]; ring }
    have hD0 := hD D (fun s hs => by
      show coeff d (ψ s) - coeff d (τ s) = 0
      rw [hS s hs, sub_self])
    intro f
    have := congrArg (fun E : Derivation k K K => E f) hD0
    simp only [Derivation.zero_apply] at this
    exact sub_eq_zero.1 this
  ext f d
  exact key _ d rfl f

noncomputable def reparametrizedCoordinates {σ' : Type} {r' c' d' : ℕ} (τ : K →ₐ[k] MvPowerSeries σ' K) (e' : Fin r' → Kˣ)
    (y' : Fin c' → K) (W' : Fin d' → K) : (Fin r' ⊕ Fin c' ⊕ Fin d') → MvPowerSeries σ' K :=
  Sum.elim (fun j => τ (e' j) * C ((e' j : K)⁻¹) - 1)
    (Sum.elim (fun j => τ (y' j) - C (y' j)) (fun j => τ (W' j) - C (W' j)))

theorem constantCoeff_reparametrizedCoordinates {σ' : Type} {r' c' d' : ℕ} (τ : K →ₐ[k] MvPowerSeries σ' K) (e' : Fin r' → Kˣ)
    (y' : Fin c' → K) (W' : Fin d' → K) (hτ0 : ∀ f, constantCoeff (τ f) = f) (i) :
    constantCoeff (reparametrizedCoordinates τ e' y' W' i) = 0 := by
  rcases i with j | j | j <;> simp [reparametrizedCoordinates, hτ0]

theorem constantCoeff_subst_of_constantCoeff_eq_zero {σ σ' : Type} [Finite σ] {a : σ → MvPowerSeries σ' K}
    (ha : ∀ i, constantCoeff (a i) = 0) (F : MvPowerSeries σ K) :
    constantCoeff (subst a F) = constantCoeff F := by
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero ha
  have : F = C (constantCoeff F) + (F - C (constantCoeff F)) := by ring
  rw [this, subst_add hs, subst_C, map_add, constantCoeff_subst_eq_zero hs ha (by simp)]
  simp

theorem apply_eq_subst_reparametrizedCoordinates {σ' : Type} {r' c' d' : ℕ} (e' : Fin r' → Kˣ) (y' : Fin c' → K) (W' : Fin d' → K)
    (τ : K →ₐ[k] MvPowerSeries σ' K) (τ' : K →ₐ[k] MvPowerSeries (Fin r' ⊕ Fin c' ⊕ Fin d') K)
    (hτ0 : ∀ f, constantCoeff (τ f) = f) (hτ' : IsTaylorMap (k := k) e' y' W' 1 τ')
    (hDer : ∀ D : Derivation k K K, (∀ j, D (e' j) = 0) → (∀ j, D (y' j) = 0) →
      (∀ j, D (W' j) = 0) → D = 0) :
    ∀ f, τ f = subst (reparametrizedCoordinates τ e' y' W') (τ' f) := by
  have h0 := constantCoeff_reparametrizedCoordinates τ e' y' W' hτ0
  have hs : HasSubst (reparametrizedCoordinates τ e' y' W') := hasSubst_of_constantCoeff_zero h0
  let ψ : K →ₐ[k] MvPowerSeries σ' K := ((substAlgHom hs).restrictScalars k).comp τ'
  have hψ : ∀ f, ψ f = subst (reparametrizedCoordinates τ e' y' W') (τ' f) := fun f => by
    simp [ψ, coe_substAlgHom]
  obtain ⟨h1, h2, h3, h4⟩ := hτ'
  have key : τ = ψ := by
    refine eq_of_eqOn_of_derivation_eq_zero (Set.range (fun j => (e' j : K)) ∪ Set.range y' ∪ Set.range W') τ ψ hτ0
      (fun f => by rw [hψ, constantCoeff_subst_of_constantCoeff_eq_zero h0, h1]) ?_ ?_
    · rintro s ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
      · rw [hψ, h2, subst_mul hs, subst_C, subst_add hs, subst_mul hs, subst_C, subst_X hs]
        simp only [reparametrizedCoordinates, Sum.elim_inl, map_one]
        rw [show (1 : MvPowerSeries (Fin r' ⊕ Fin c' ⊕ Fin d') K) = C 1 from (map_one _).symm, subst_C]
        simp only [map_one, one_mul]
        rw [show C (e' j : K) * (1 + (τ (e' j) * C ((e' j : K)⁻¹) - 1)) =
          τ (e' j) * (C (e' j : K) * C ((e' j : K)⁻¹)) by ring, ← map_mul, mul_inv_cancel₀ (Units.ne_zero _), map_one, mul_one]
      · rw [hψ, h3, subst_add hs, subst_C, subst_mul hs, subst_C, subst_X hs]
        simp [reparametrizedCoordinates]
      · rw [hψ, h4, subst_add hs, subst_C, subst_mul hs, subst_C, subst_X hs]
        simp [reparametrizedCoordinates]
    · intro D hD
      exact hDer D (fun j => hD _ (Or.inl (Or.inl ⟨j, rfl⟩))) (fun j => hD _ (Or.inl (Or.inr ⟨j, rfl⟩)))
        (fun j => hD _ (Or.inr ⟨j, rfl⟩))
  intro f
  rw [← hψ, ← key]

theorem derivation_eq_zero_of_isEtaleInclusion (P A : Subalgebra vk.integer K) (h : P ≤ A) (hE : IsEtaleInclusion P A h)
    (hfrac : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b)
    (D : Derivation k K K) (hP : ∀ p ∈ P, D p = 0) : D = 0 := by
  letI : Algebra P A := (Subalgebra.inclusion h).toRingHom.toAlgebra
  haveI : Algebra.Etale P A := hE
  haveI : IsScalarTower P A K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let D' : Derivation P A K :=
    { toFun := fun a => D (a : K)
      map_add' := fun a b => by simp
      map_smul' := fun p a => by
        show D (((p : K) * (a : K))) = (p : K) * D (a : K)
        rw [Derivation.leibniz, hP p p.2, smul_zero, add_zero, smul_eq_mul]
      map_one_eq_zero' := by simp
      leibniz' := fun a b => by
        show D ((a : K) * (b : K)) = (a : K) * D b + (b : K) * D a
        rw [Derivation.leibniz]; rfl }
  have hA : ∀ a : A, D (a : K) = 0 := by
    intro a
    have h1 : D' a = D'.liftKaehlerDifferential (KaehlerDifferential.D P A a) :=
      (Derivation.liftKaehlerDifferential_comp_D D' a).symm
    rw [Subsingleton.elim (KaehlerDifferential.D P A a) 0, map_zero] at h1
    exact h1
  ext x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x
  have hb' := hA ⟨b, hb⟩
  have ha' := hA ⟨a, ha⟩
  simp only at ha' hb'
  have : D (a / b * b) = D a := by rw [div_mul_cancel₀ a hb0]
  rw [Derivation.leibniz, ha', smul_eq_mul, smul_eq_mul, hb', mul_zero, zero_add] at this
  simp only [Derivation.zero_apply]
  exact (mul_eq_zero.1 this).resolve_left hb0

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters

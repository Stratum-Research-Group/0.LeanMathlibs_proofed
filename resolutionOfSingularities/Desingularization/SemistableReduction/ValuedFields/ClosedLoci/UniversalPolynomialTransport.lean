import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.SubstitutionLinearPart
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberBaseChange Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.HullAlgebraicity

section
variable {τ σ : Type} {R S : Type u} [CommRing R] [CommRing S]

lemma one_le_order_map (j : R →+* S) {f : MvPowerSeries τ R} (hf : order 1 f) : order 1 (map j f) :=
  order_eq_one_iff.2 (by rw [constantCoeff_map, order_eq_one_iff.1 hf, map_zero])

lemma constantCoeff_subst [Finite σ] {a : σ → MvPowerSeries τ R} (ha : ∀ i, order 1 (a i)) (f : MvPowerSeries σ R) :
    constantCoeff (subst a f) = constantCoeff f := by
  have hs := hasSubst_of_order_pos ha
  have e : f = C (constantCoeff f) + (f - C (constantCoeff f)) := by ring
  conv_lhs => rw [e]
  rw [subst_add hs, subst_C, map_add, constantCoeff_C,
    constantCoeff_subst_eq_zero hs (fun i => order_eq_one_iff.1 (ha i)) (by simp), add_zero]

lemma map_map {T : Type u} [CommRing T] (i : R →+* S) (j : S →+* T) (f : MvPowerSeries τ R) :
    map (j.comp i) f = map j (map i f) := by
  ext I; simp [coeff_map]

lemma transport [Finite σ] {τ' : Type} [Finite τ'] (j : R →+* S) (ae : τ' → MvPowerSeries τ S)
    (hae : ∀ s, order 1 (ae s)) {ρ : σ → MvPowerSeries τ' R} (hρ : ∀ b, order 1 (ρ b)) (f : MvPowerSeries σ R) :
    subst (fun b => subst ae (map j (ρ b))) (map j f) = subst ae (map j (subst ρ f)) := by
  have hρj : ∀ b, order 1 (map j (ρ b)) := fun b => one_le_order_map j (hρ b)
  rw [map_subst (hasSubst_of_order_pos hρ), subst_comp_subst_apply (hasSubst_of_order_pos hρj) (hasSubst_of_order_pos hae)]

lemma linearPartMatrix_map {m : ℕ} {T : Type u} [Field T] {U : Type u} [Field U] (g : T →+* U)
    (f : Fin m → MvPowerSeries (Fin m) T) :
    (linearMap fun a => map g (f a)).det = g (linearMap f).det := by
  unfold linearMap
  rw [RingHom.map_det]
  congr 1
end

section
variable {σ' : Type} [Fintype σ'] {R : Type u} [CommRing R]

lemma order_rename (e : σ' ≃ Fin (Fintype.card σ')) :
    ∀ s, order 1 ((fun s => (X (e s) : MvPowerSeries (Fin (Fintype.card σ')) R)) s) := fun s => order_X _

lemma rename_leftInverse (e : σ' ≃ Fin (Fintype.card σ')) (f : MvPowerSeries σ' R) :
    subst (fun t => (X (e.symm t) : MvPowerSeries σ' R)) (subst (fun s => (X (e s) : MvPowerSeries _ R)) f) = f := by
  rw [subst_comp_subst_apply (hasSubst_of_order_pos (order_rename e)) (hasSubst_of_order_pos fun t => order_X _)]
  have : (fun s => subst (fun t => (X (e.symm t) : MvPowerSeries σ' R)) (X (e s) : MvPowerSeries _ R)) = X := by
    funext s
    rw [subst_X (hasSubst_of_order_pos fun t => order_X _), Equiv.symm_apply_apply]
  rw [this, subst_self]; rfl
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P]

theorem exists_universal_polynomial (hBig : largeExtension.{u} k) (η : K →ₐ[k] P)
    {M B₀ : IntermediateField k K} {m : ℕ} {Ψ : M →ₐ[k] GlobalFrames.series m P} (hP : AffineSemistableModels.PolynomialChartData η M B₀ Ψ)
    (y : Fin m → M) (hlin : Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart (fun a => Ψ (y a)) ≠ 0)
    (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (i : P →ₐ[k] Q) (hi : iso i)
    (σ' : Type) [Fintype σ'] (Ψ₁ : M →ₐ[k] MvPowerSeries σ' Q)
    (h1 : ∀ h : M, constantCoeff (Ψ₁ h) = i (η h)) (h2 : ∀ (h : M) I, ‖coeff I (Ψ₁ h)‖ ≤ ‖i (η h)‖)
    (h3 : ∀ h : M, (h : K) ∈ B₀ → Ψ₁ h = C (i (η h))) :
    ∃ τ : Fin m → MvPowerSeries σ' Q, (∀ l, IntegralityCondition (τ l) ∧ constantCoeff (τ l) = 0) ∧
      ∀ h, Ψ₁ h = subst τ (map (i : P →+* Q) (Ψ h)) := by
  classical
  obtain ⟨Q', _, _, _, j, hQ'big, hj, -⟩ := hBig Q 0
  set e := Fintype.equivFin σ'
  set n' := Fintype.card σ'
  set ae : σ' → MvPowerSeries (Fin n') Q' := fun s => X (e s) with hae_def
  have hae : ∀ s, order 1 (ae s) := order_rename e
  have haeI : ∀ s, IntegralityCondition (ae s) := fun s => hasIntegralCoeffs_X _
  set Ψ₃ : M →ₐ[k] GlobalFrames.series n' Q' := substAlgHom (hasSubst_of_order_pos hae) (mapAlgebra j Ψ₁) with hΨ₃
  have hΨ₃a : ∀ h, Ψ₃ h = subst ae (map (j : Q →+* Q') (Ψ₁ h)) := fun h => by simp [hΨ₃]
  let E₂ : AffineSemistableModels.FieldExtensionData k P := { Q := Q', big := hQ'big, i := j.comp i, iso := fun x => (hj (i x)).trans (hi x) }
  have hE₂ : ∀ x, E₂.i x = j (i x) := fun x => rfl
  obtain ⟨τ₃, hτ₃, hτ₃eq⟩ := hP.max E₂ n' Ψ₃
    (fun h => by rw [hΨ₃a, constantCoeff_subst hae, constantCoeff_map, h1]; rfl)
    (fun h I => by
      rw [hΨ₃a]
      refine isBounded_subst hae haeI (norm_nonneg _) (fun J => ?_) I
      rw [coeff_map]; exact ((hj _).trans_le (h2 h J)).trans (hi _).le)
    (fun h hh => by rw [hΨ₃a, h3 h hh, map_C, subst_C]; rfl)
  set φ : Fin m → GlobalFrames.series m P := fun a => Ψ (y a) - C (η (y a)) with hφ
  have hφ0 : ∀ a, constantCoeff (φ a) = 0 := fun a => by simp [hφ, hP.const]
  have hlinφ : (linearMap φ).det = Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart (fun a => Ψ (y a)) := by
    unfold linearMap Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart; congr 1; ext a b
    simp [hφ, coeff_C]
  set φQ : Fin m → GlobalFrames.series m Q := fun a => map (i : P →+* Q) (φ a) with hφQ
  have hφQ0 : ∀ a, constantCoeff (φQ a) = 0 := fun a => by simp [hφQ, hφ0]
  have hdetQ : (linearMap φQ).det ≠ 0 := by
    rw [linearPartMatrix_map, hlinφ]; exact (map_ne_zero _).mpr hlin
  have hABQ : linearMap φQ * (linearMap φQ)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetQ)
  set ψQ : Fin m → MvPowerSeries σ' Q := fun a => Ψ₁ (y a) - C (i (η (y a))) with hψQ
  have hψQ1 : ∀ a, order 1 (ψQ a) := fun a => order_eq_one_iff.2 (by simp [hψQ, h1])
  obtain ⟨ρ, hρ1, hρ⟩ := exists_solution (E := φQ) (A := linearMap φQ) (B := (linearMap φQ)⁻¹) hφQ0
    (fun _ _ => rfl) hABQ hψQ1
  set ρ' : Fin m → GlobalFrames.series n' Q' := fun b => subst ae (map (j : Q →+* Q') (ρ b)) with hρ'
  set φ' : Fin m → GlobalFrames.series m Q' := fun a => map (j : Q →+* Q') (φQ a) with hφ'
  have hφ'0 : ∀ a, constantCoeff (φ' a) = 0 := fun a => by simp [hφ', hφQ0]
  have hdet' : (linearMap φ').det ≠ 0 := by
    rw [linearPartMatrix_map]; exact (map_ne_zero _).mpr hdetQ
  set ψ' : Fin m → GlobalFrames.series n' Q' := fun a => Ψ₃ (y a) - C (j (i (η (y a)))) with hψ'
  have hτ₃1 : ∀ b, order 1 (τ₃ b) := fun b => order_eq_one_iff.2 (hτ₃ b).2
  have hρ'1 : ∀ b, order 1 (ρ' b) := fun b =>
    order_eq_one_iff.2 (by rw [hρ', constantCoeff_subst hae, constantCoeff_map, order_eq_one_iff.1 (hρ1 b), map_zero])
  have hA : ∀ a, subst τ₃ (φ' a) = ψ' a := fun a => by
    have e1 : φ' a = map (E₂.i : P →+* Q') (Ψ (y a)) - C (j (i (η (y a)))) := by
      simp only [hφ', hφQ, hφ, map_sub, map_C]; rw [← map_map]; rfl
    rw [e1, subst_sub (hasSubst_of_order_pos hτ₃1), subst_C, ← hτ₃eq]
  have hB : ∀ a, subst ρ' (φ' a) = ψ' a := fun a => by
    rw [hφ', transport (j : Q →+* Q') ae hae hρ1, hρ]
    show subst ae (map (j : Q →+* Q') (ψQ a)) = Ψ₃ (y a) - C (j (i (η (y a))))
    rw [hΨ₃a]
    simp only [hψQ, map_sub, map_C, subst_sub (hasSubst_of_order_pos hae), subst_C]
    rfl
  obtain ⟨G, hG1, -, hGX, -⟩ := exists_leftInverse hφ'0 hdet'
  have uniq : ∀ τ : Fin m → GlobalFrames.series n' Q', (∀ b, order 1 (τ b)) → (∀ a, subst τ (φ' a) = ψ' a) →
      ∀ b, τ b = subst ψ' (G b) := by
    intro τ hτ hτa b
    have hφ'1 : ∀ a, order 1 (φ' a) := fun a => order_eq_one_iff.2 (hφ'0 a)
    rw [← subst_X (R := Q') (hasSubst_of_order_pos hτ) b, ← hGX b,
      subst_comp_subst_apply (hasSubst_of_order_pos hφ'1) (hasSubst_of_order_pos hτ), funext hτa]
  have hτρ : τ₃ = ρ' := funext fun b => (uniq τ₃ hτ₃1 hA b).trans (uniq ρ' hρ'1 hB b).symm
  refine ⟨ρ, fun l => ⟨?_, order_eq_one_iff.1 (hρ1 l)⟩, fun h => ?_⟩
  · have hr : map (j : Q →+* Q') (ρ l) = subst (fun t => (X (e.symm t) : MvPowerSeries σ' Q')) (ρ' l) := by
      rw [hρ', rename_leftInverse e]
    have hI : IntegralityCondition (map (j : Q →+* Q') (ρ l)) := by
      rw [hr]
      refine hasIntegralCoeffs_subst (fun t => order_X _) (fun t => hasIntegralCoeffs_X _) ?_
      rw [← hτρ]; exact fun I => (hτ₃ l).1 I
    intro I
    have := hI I
    rwa [coeff_map, show ((j : Q →+* Q') (coeff I (ρ l))) = j (coeff I (ρ l)) from rfl, hj] at this
  · have key : subst ae (map (j : Q →+* Q') (Ψ₁ h)) =
        subst ae (map (j : Q →+* Q') (subst ρ (map (i : P →+* Q) (Ψ h)))) := by
      rw [← hΨ₃a, hτ₃eq, hτρ, ← transport (j : Q →+* Q') ae hae hρ1, ← map_map]; rfl
    have key2 := congrArg (subst (fun t => (X (e.symm t) : MvPowerSeries σ' Q'))) key
    rw [rename_leftInverse e, rename_leftInverse e] at key2
    ext I
    have := congrArg (coeff I) key2
    rw [coeff_map, coeff_map] at this
    exact j.injective this
end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.HullAlgebraicity

import Desingularization.SemistableReduction.TaylorPolydiscs.SubstitutionSystem
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.UniversalPolydiscs.UniversalPolydiscFibers Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.AlgebraicIndependenceOfJacobian

section
variable {τ σ : Type} {R S : Type u} [CommRing R] [CommRing S]

lemma isOrderAtLeast_one_map (j : R →+* S) {f : MvPowerSeries τ R} (hf : IsOrderAtLeast 1 f) : IsOrderAtLeast 1 (map j f) :=
  isOrderAtLeast_one_iff.2 (by rw [constantCoeff_map, isOrderAtLeast_one_iff.1 hf, map_zero])

lemma constantCoeff_subst_of_isOrderAtLeast_one [Finite σ] {a : σ → MvPowerSeries τ R} (ha : ∀ i, IsOrderAtLeast 1 (a i)) (f : MvPowerSeries σ R) :
    constantCoeff (subst a f) = constantCoeff f := by
  have hs := hasSubst_of_isOrderAtLeast_one ha
  have e : f = C (constantCoeff f) + (f - C (constantCoeff f)) := by ring
  conv_lhs => rw [e]
  rw [subst_add hs, subst_C, map_add, constantCoeff_C,
    constantCoeff_subst_eq_zero hs (fun i => isOrderAtLeast_one_iff.1 (ha i)) (by simp), add_zero]

lemma map_comp_apply {T : Type u} [CommRing T] (i : R →+* S) (j : S →+* T) (f : MvPowerSeries τ R) :
    map (j.comp i) f = map j (map i f) := by
  ext I; simp [coeff_map]

lemma subst_subst_map_eq_subst_map_subst [Finite σ] {τ' : Type} [Finite τ'] (j : R →+* S) (ae : τ' → MvPowerSeries τ S)
    (hae : ∀ s, IsOrderAtLeast 1 (ae s)) {ρ : σ → MvPowerSeries τ' R} (hρ : ∀ b, IsOrderAtLeast 1 (ρ b)) (f : MvPowerSeries σ R) :
    subst (fun b => subst ae (map j (ρ b))) (map j f) = subst ae (map j (subst ρ f)) := by
  have hρj : ∀ b, IsOrderAtLeast 1 (map j (ρ b)) := fun b => isOrderAtLeast_one_map j (hρ b)
  rw [map_subst (hasSubst_of_isOrderAtLeast_one hρ), subst_comp_subst_apply (hasSubst_of_isOrderAtLeast_one hρj) (hasSubst_of_isOrderAtLeast_one hae)]

lemma det_linearPartMatrix_map {m : ℕ} {T : Type u} [Field T] {U : Type u} [Field U] (g : T →+* U)
    (f : Fin m → MvPowerSeries (Fin m) T) :
    (linearPartMatrix fun a => map g (f a)).det = g (linearPartMatrix f).det := by
  unfold linearPartMatrix
  rw [RingHom.map_det]
  congr 1
end

section
variable {σ' : Type} [Fintype σ'] {R : Type u} [CommRing R]

lemma isOrderAtLeast_one_X_equiv (e : σ' ≃ Fin (Fintype.card σ')) :
    ∀ s, IsOrderAtLeast 1 ((fun s => (X (e s) : MvPowerSeries (Fin (Fintype.card σ')) R)) s) := fun s => isOrderAtLeast_one_X _

lemma subst_X_equiv_symm_subst_X_equiv (e : σ' ≃ Fin (Fintype.card σ')) (f : MvPowerSeries σ' R) :
    subst (fun t => (X (e.symm t) : MvPowerSeries σ' R)) (subst (fun s => (X (e s) : MvPowerSeries _ R)) f) = f := by
  rw [subst_comp_subst_apply (hasSubst_of_isOrderAtLeast_one (isOrderAtLeast_one_X_equiv e)) (hasSubst_of_isOrderAtLeast_one fun t => isOrderAtLeast_one_X _)]
  have : (fun s => subst (fun t => (X (e.symm t) : MvPowerSeries σ' R)) (X (e s) : MvPowerSeries _ R)) = X := by
    funext s
    rw [subst_X (hasSubst_of_isOrderAtLeast_one fun t => isOrderAtLeast_one_X _), Equiv.symm_apply_apply]
  rw [this, subst_self]; rfl
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P]

theorem exists_subst_eq_of_isUniversalPolydisc (hBig : ExistsBigExtension.{u} k) (η : K →ₐ[k] P) (hPtriv : ∀ c : k, c ≠ 0 → ‖algebraMap k P c‖ = 1)
    {M B₀ : IntermediateField k K} {m : ℕ} {Ψ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hP : AffinoidFrames.IsUniversalPolydisc η M B₀ Ψ)
    (y : Fin m → M) (hlin : Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin (fun a => Ψ (y a)) ≠ 0)
    (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (i : P →ₐ[k] Q) (hi : IsIsometric i)
    (σ' : Type) [Fintype σ'] (Ψ₁ : M →ₐ[k] MvPowerSeries σ' Q)
    (h1 : ∀ h : M, constantCoeff (Ψ₁ h) = i (η h)) (h2 : ∀ (h : M) I, ‖coeff I (Ψ₁ h)‖ ≤ ‖i (η h)‖)
    (h3 : ∀ h : M, (h : K) ∈ B₀ → Ψ₁ h = C (i (η h))) :
    ∃ τ : Fin m → MvPowerSeries σ' Q, (∀ l, CoeffsNormLeOne (τ l) ∧ constantCoeff (τ l) = 0) ∧
      ∀ h, Ψ₁ h = subst τ (map (i : P →+* Q) (Ψ h)) := by
  classical
  have hQtriv : ∀ c : k, c ≠ 0 → ‖algebraMap k Q c‖ = 1 := fun c hc => by
    rw [← i.commutes, hi]; exact hPtriv c hc
  obtain ⟨Q', _, _, _, j, hQ'big, hj, -⟩ := hBig Q hQtriv 0
  set e := Fintype.equivFin σ'
  set n' := Fintype.card σ'
  set ae : σ' → MvPowerSeries (Fin n') Q' := fun s => X (e s) with hae_def
  have hae : ∀ s, IsOrderAtLeast 1 (ae s) := isOrderAtLeast_one_X_equiv e
  have haeI : ∀ s, CoeffsNormLeOne (ae s) := fun s => coeffsNormLeOne_X _
  set Ψ₃ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n' Q' := substSystem (hasSubst_of_isOrderAtLeast_one hae) (mapCoeffs j Ψ₁) with hΨ₃
  have hΨ₃a : ∀ h, Ψ₃ h = subst ae (map (j : Q →+* Q') (Ψ₁ h)) := fun h => by simp [hΨ₃]
  let E₂ : AffinoidFrames.BigIsometricExtension k P := { Q := Q', big := hQ'big, i := j.comp i, iso := fun x => (hj (i x)).trans (hi x) }
  have hE₂ : ∀ x, E₂.i x = j (i x) := fun x => rfl
  obtain ⟨τ₃, hτ₃, hτ₃eq⟩ := hP.max E₂ n' Ψ₃
    (fun h => by rw [hΨ₃a, constantCoeff_subst_of_isOrderAtLeast_one hae, constantCoeff_map, h1]; rfl)
    (fun h I => by
      rw [hΨ₃a]
      refine norm_coeff_subst_le_of_forall_norm_coeff_le hae haeI (norm_nonneg _) (fun J => ?_) I
      rw [coeff_map]; exact ((hj _).trans_le (h2 h J)).trans (hi _).le)
    (fun h hh => by rw [hΨ₃a, h3 h hh, map_C, subst_C]; rfl)
  set φ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P := fun a => Ψ (y a) - C (η (y a)) with hφ
  have hφ0 : ∀ a, constantCoeff (φ a) = 0 := fun a => by simp [hφ, hP.const]
  have hlinφ : (linearPartMatrix φ).det = Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin (fun a => Ψ (y a)) := by
    unfold linearPartMatrix Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin; congr 1; ext a b
    simp [hφ, coeff_C]
  set φQ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q := fun a => map (i : P →+* Q) (φ a) with hφQ
  have hφQ0 : ∀ a, constantCoeff (φQ a) = 0 := fun a => by simp [hφQ, hφ0]
  have hdetQ : (linearPartMatrix φQ).det ≠ 0 := by
    rw [det_linearPartMatrix_map, hlinφ]; exact (map_ne_zero _).mpr hlin
  have hABQ : linearPartMatrix φQ * (linearPartMatrix φQ)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetQ)
  set ψQ : Fin m → MvPowerSeries σ' Q := fun a => Ψ₁ (y a) - C (i (η (y a))) with hψQ
  have hψQ1 : ∀ a, IsOrderAtLeast 1 (ψQ a) := fun a => isOrderAtLeast_one_iff.2 (by simp [hψQ, h1])
  obtain ⟨ρ, hρ1, hρ⟩ := exists_subst_eq (E := φQ) (A := linearPartMatrix φQ) (B := (linearPartMatrix φQ)⁻¹) hφQ0
    (fun _ _ => rfl) hABQ hψQ1
  set ρ' : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n' Q' := fun b => subst ae (map (j : Q →+* Q') (ρ b)) with hρ'
  set φ' : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q' := fun a => map (j : Q →+* Q') (φQ a) with hφ'
  have hφ'0 : ∀ a, constantCoeff (φ' a) = 0 := fun a => by simp [hφ', hφQ0]
  have hdet' : (linearPartMatrix φ').det ≠ 0 := by
    rw [det_linearPartMatrix_map]; exact (map_ne_zero _).mpr hdetQ
  set ψ' : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n' Q' := fun a => Ψ₃ (y a) - C (j (i (η (y a)))) with hψ'
  have hτ₃1 : ∀ b, IsOrderAtLeast 1 (τ₃ b) := fun b => isOrderAtLeast_one_iff.2 (hτ₃ b).2
  have hρ'1 : ∀ b, IsOrderAtLeast 1 (ρ' b) := fun b =>
    isOrderAtLeast_one_iff.2 (by rw [hρ', constantCoeff_subst_of_isOrderAtLeast_one hae, constantCoeff_map, isOrderAtLeast_one_iff.1 (hρ1 b), map_zero])
  have hA : ∀ a, subst τ₃ (φ' a) = ψ' a := fun a => by
    have e1 : φ' a = map (E₂.i : P →+* Q') (Ψ (y a)) - C (j (i (η (y a)))) := by
      simp only [hφ', hφQ, hφ, map_sub, map_C]; rw [← map_comp_apply]; rfl
    rw [e1, subst_sub (hasSubst_of_isOrderAtLeast_one hτ₃1), subst_C, ← hτ₃eq]
  have hB : ∀ a, subst ρ' (φ' a) = ψ' a := fun a => by
    rw [hφ', subst_subst_map_eq_subst_map_subst (j : Q →+* Q') ae hae hρ1, hρ]
    show subst ae (map (j : Q →+* Q') (ψQ a)) = Ψ₃ (y a) - C (j (i (η (y a))))
    rw [hΨ₃a]
    simp only [hψQ, map_sub, map_C, subst_sub (hasSubst_of_isOrderAtLeast_one hae), subst_C]
    rfl
  obtain ⟨G, hG1, -, hGX, -⟩ := exists_subst_inverse_of_det_ne_zero hφ'0 hdet'
  have uniq : ∀ τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n' Q', (∀ b, IsOrderAtLeast 1 (τ b)) → (∀ a, subst τ (φ' a) = ψ' a) →
      ∀ b, τ b = subst ψ' (G b) := by
    intro τ hτ hτa b
    have hφ'1 : ∀ a, IsOrderAtLeast 1 (φ' a) := fun a => isOrderAtLeast_one_iff.2 (hφ'0 a)
    rw [← subst_X (R := Q') (hasSubst_of_isOrderAtLeast_one hτ) b, ← hGX b,
      subst_comp_subst_apply (hasSubst_of_isOrderAtLeast_one hφ'1) (hasSubst_of_isOrderAtLeast_one hτ), funext hτa]
  have hτρ : τ₃ = ρ' := funext fun b => (uniq τ₃ hτ₃1 hA b).trans (uniq ρ' hρ'1 hB b).symm
  refine ⟨ρ, fun l => ⟨?_, isOrderAtLeast_one_iff.1 (hρ1 l)⟩, fun h => ?_⟩
  · have hr : map (j : Q →+* Q') (ρ l) = subst (fun t => (X (e.symm t) : MvPowerSeries σ' Q')) (ρ' l) := by
      rw [hρ', subst_X_equiv_symm_subst_X_equiv e]
    have hI : CoeffsNormLeOne (map (j : Q →+* Q') (ρ l)) := by
      rw [hr]
      refine coeffsNormLeOne_subst (fun t => isOrderAtLeast_one_X _) (fun t => coeffsNormLeOne_X _) ?_
      rw [← hτρ]; exact fun I => (hτ₃ l).1 I
    intro I
    have := hI I
    rwa [coeff_map, show ((j : Q →+* Q') (coeff I (ρ l))) = j (coeff I (ρ l)) from rfl, hj] at this
  · have key : subst ae (map (j : Q →+* Q') (Ψ₁ h)) =
        subst ae (map (j : Q →+* Q') (subst ρ (map (i : P →+* Q) (Ψ h)))) := by
      rw [← hΨ₃a, hτ₃eq, hτρ, ← subst_subst_map_eq_subst_map_subst (j : Q →+* Q') ae hae hρ1, ← map_comp_apply]; rfl
    have key2 := congrArg (subst (fun t => (X (e.symm t) : MvPowerSeries σ' Q'))) key
    rw [subst_X_equiv_symm_subst_X_equiv e, subst_X_equiv_symm_subst_X_equiv e] at key2
    ext I
    have := congrArg (coeff I) key2
    rw [coeff_map, coeff_map] at this
    exact j.injective this
end

end Desingularization.SemistableReduction.UniversalPolydiscs.AlgebraicIndependenceOfJacobian

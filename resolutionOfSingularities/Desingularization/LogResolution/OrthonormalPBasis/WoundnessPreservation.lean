import Desingularization.LogResolution.OrthonormalPBasis.WoundnessReflection
open Finset MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.AnisotropicDescent

lemma map_aeval_of_comp_algebraMap {κ R S : Type u} [CommRing κ] [CommRing R] [CommRing S] [Algebra κ R] [Algebra κ S]
    (f : R →+* S) (hf : f.comp (algebraMap κ R) = algebraMap κ S) {σ : Type*} (x : σ → R)
    (q : MvPolynomial σ κ) : f (aeval x q) = aeval (fun i => f (x i)) q := by
  rw [aeval_def, aeval_def, MvPolynomial.eval₂_comp_left, hf]
  rfl

lemma isWound_image_map {p : ℕ} [Fact p.Prime] (hUnitriangularTowers : UnipotentTowerIntegralBasisProperties.{u}) (hCharVanishingOnStab : ExistsIntegralCharacterVanishingOnStabilizer.{u})
    (hCharSplitting : CharacterSplitsAnisotropically.{u} p) (hPA : PolyMapToAnisotropicKernelEqZero.{u} p) {κ κ' : Type u} [Field κ] [Field κ']
    [CharP κ p] (φ : κ →+* κ') {j e m : ℕ} {u : Fin j → κ} (b : Fin e → κ')
    (J : Set (MvPolynomial (Fin m) κ)) (hu : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsPBasis p u) (hu' : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsPBasis p (Sum.elim (fun s => φ (u s)) b))
    (hJ : TotalDegreeBounded J) (hW : IsWound J) : IsWound (MvPolynomial.map φ '' J) := by
  intro γ hγ h0
  obtain ⟨hmo, hUT, hsub, -, -⟩ := hUnitriangularTowers
  obtain ⟨mo, hgood⟩ := hmo m
  let F := SeparableClosure κ'
  let ψ : κ' →+* F := algebraMap κ' F
  let _ : Algebra κ (Polynomial F) := ((Polynomial.C.comp ψ).comp φ).toAlgebra
  let _ : Algebra κ F := (ψ.comp φ).toAlgebra
  have : CharP κ' p := charP_of_injective_ringHom φ.injective p
  have hst : MemUnitriangularStabilizer (algebraMap κ (Polynomial F)) J γ := by
    refine ⟨hγ.1, ?_⟩
    have := hγ.2
    rw [spanMap_image_map] at this
    exact this
  have hF : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsPBasis p (Sum.elim (fun s => (ψ.comp φ) (u s)) (fun s => ψ (b s))) := by
    have h := isPBasis_algebraMap_of_isSeparable (K := κ') (L := F) hu'
    have e : (fun s => algebraMap κ' F (Sum.elim (fun s => φ (u s)) b s)) =
        Sum.elim (fun s => (ψ.comp φ) (u s)) (fun s => ψ (b s)) := by
      funext s; cases s <;> rfl
    rw [e] at h
    exact h
  have hcomp0 : (Polynomial.constantCoeff : Polynomial F →+* F).comp (algebraMap κ (Polynomial F)) =
      algebraMap κ F := by
    refine RingHom.ext fun c => ?_
    change Polynomial.constantCoeff (Polynomial.C (ψ (φ c))) = ψ (φ c)
    simp
  have claim : ∀ (n : ℕ) (T : UnipotentCoordinateTower κ m n), ∀ g ∈ T.points (Polynomial F),
      MemUnitriangularStabilizer (algebraMap κ (Polynomial F)) J g → g.map Polynomial.constantCoeff = 1 → g = 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro T g hg hgst hg0
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨x, hx⟩ := hg
      change T.S.map (aeval x) = g at hx
      have hx0 : x = 0 := Subsingleton.elim _ _
      rw [hx0, matrix_map_aeval_zero] at hx
      exact hx.symm
    obtain ⟨c, hcC, hcne, hcS, -⟩ := hCharVanishingOnStab κ m n T J mo hgood hn hJ hW
    have hc0 := hcS (Polynomial F) g hg hgst
    obtain ⟨r, e', T', d, α, hr, hre, ha, hchar, hR⟩ := hCharSplitting κ m n T c hcC hcne
    obtain ⟨hIm, hval⟩ := hR (Polynomial F)
    set y : Fin r → Polynomial F := fun l => aeval (entries g) (T'.ξ (Fin.castAdd e' l)) with hydef
    have hadd : evalAdditivePolynomial p d α y = 0 := by rw [← hval g hg]; exact hc0
    have hy0 : ∀ l, Polynomial.constantCoeff (y l) = 0 := by
      intro l
      rw [hydef]
      simp only
      rw [map_aeval_of_comp_algebraMap _ hcomp0]
      have : (fun i : Fin m × Fin m => Polynomial.constantCoeff (entries g i)) = entries (1 : Matrix (Fin m) (Fin m) F) := by
        funext i
        have := congrFun (congrFun hg0 i.1) i.2
        simpa [entries] using this
      rw [this]
      exact aeval_entries_one_eq_zero_of_isCharacter T _ (hchar l) F
    let eq := MvPolynomial.uniqueAlgEquiv F (PUnit : Type)
    let α' : Fin r → ℕ → F := fun l i => (ψ.comp φ) (α l i)
    have ha' : IsAnisotropicPrincipalPart p d α' := fun x hx => eq_zero_of_sum_eq_zero_of_isAnisotropicPrincipalPart (ψ.comp φ) hu (fun s => ψ (b s)) hF d α ha x hx
    let f : Fin r → MvPolynomial PUnit F := fun l => eq.symm (y l)
    have hf : evalAdditivePolynomial p d α' f = 0 := by
      apply eq.injective
      rw [map_zero, ← hadd]
      simp only [evalAdditivePolynomial, map_sum, map_mul, map_pow, f, AlgEquiv.apply_symm_apply, AlgEquiv.commutes]
      rfl
    have hcc : ∀ l, constantCoeff (f l) = 0 := by
      intro l
      rw [← MvPolynomial.eval_zero]
      show MvPolynomial.eval₂ (RingHom.id F) (0 : PUnit.{1} → F) (eq.symm (y l)) = 0
      rw [MvPolynomial.eval₂_uniqueAlgEquiv_symm, Pi.zero_apply, Polynomial.eval₂_id,
        ← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.constantCoeff_apply, hy0 l]
    have hf0 := hPA F r d α' ha' PUnit f hf hcc
    have hyz : ∀ l, y l = 0 := by
      intro l
      have := congrFun hf0 l
      simp only [f, Pi.zero_apply] at this
      have h2 := congrArg eq this
      rwa [AlgEquiv.apply_symm_apply, map_zero] at h2
    obtain ⟨T'', hT''⟩ := hsub κ m r e' T'
    have hgT'' : g ∈ T''.points (Polynomial F) := by
      rw [hT'' (Polynomial F)]
      exact ⟨hIm.symm ▸ hg, hyz⟩
    exact ih e' (by omega) T'' g hgT'' hgst hg0
  obtain ⟨n, T, hT⟩ := hUT κ m
  have hγT : γ ∈ T.points (Polynomial F) := by rw [hT (Polynomial F)]; exact hγ.1
  rw [map_coeff_zero_eq_map_constantCoeff] at h0
  exact claim n T γ hγT hst h0

end Desingularization.LogResolution.AdditivePolynomials.AnisotropicDescent

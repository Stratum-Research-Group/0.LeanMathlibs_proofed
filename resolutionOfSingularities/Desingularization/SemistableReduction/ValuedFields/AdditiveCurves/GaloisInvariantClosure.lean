import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SeparableDecomposition
open scoped TensorProduct
open Polynomial Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness Desingularization.SemistableReduction.RegularModels.AdditiveCurves.FiniteDecomposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves

theorem mem_closure_of_galois_invariant : OpenFinitenessCondition.{u} := by
  intro C B K N' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hB y₀ hy₀ W hW hy₀W
  classical
  let pb : PowerBasis B K := Field.powerBasisOfFiniteOfSeparable B K
  have hx₀ : residueInvariant C B K N' y₀ ∈ specPair C B N' :=
    restrict_mem (IsScalarTower.toAlgHom C B K) (fun a => by simp [norm_algebraMap']) hy₀
  obtain ⟨Ω, _, _, _, _, ψ, ρ, φ, hP⟩ := exists_decomposition hB pb hx₀
  obtain ⟨j₀, hj₀⟩ := decomposition_fiber hx₀ hP hy₀ rfl
  obtain ⟨h, δ, hδ0, hsep⟩ := decomposition_separable hB hx₀ hP j₀
  have hδ : 0 < δ := lt_of_le_of_lt (norm_nonneg _) hδ0
  set χ := (mulMatrix pb h).charpoly
  have hprod : ∀ {Ω' : Type u} [NormedField Ω'] {ψ' : B ⊗[C] N' →+* Ω'} {ρ' : Fin pb.dim → Ω'}
      {φ' : Fin pb.dim → (K ⊗[C] N' →+* Ω')} {x : B ⊗[C] N' → ℝ}, IsPresentation pb x ψ' ρ' φ' →
      ∀ k, ‖(∏ j, (X + Polynomial.C (-φ' j h))).coeff k‖ = x (χ.coeff k) := by
    intro Ω' _ ψ' ρ' φ' x hP' k
    have e : ∏ j, (X + Polynomial.C (-φ' j h)) = χ.map ψ' := by
      rw [charpoly_map_eq pb h ψ' ρ' hP'.inj φ' hP'.hι hP'.gen]
      simp [sub_eq_add_neg]
    rw [e, coeff_map, hP'.hψ]
  let O : Set (B ⊗[C] N' → ℝ) :=
    {x | ∃ k, 0 < k ∧ k ≤ pb.dim ∧ x (χ.coeff 0) < x (χ.coeff k) * δ ^ k}
  have hO : IsOpen O := by
    have e : O = ⋃ k ∈ {k : ℕ | 0 < k ∧ k ≤ pb.dim},
        {x : B ⊗[C] N' → ℝ | x (χ.coeff 0) < x (χ.coeff k) * δ ^ k} := by
      ext x; simp [O, and_assoc]
    rw [e]
    exact isOpen_biUnion fun k _ =>
      isOpen_lt (continuous_apply _) ((continuous_apply _).mul continuous_const)
  let π : (K ⊗[C] N' → ℝ) → (B ⊗[C] N' → ℝ) := residueInvariant C B K N'
  have hπ : Continuous π := continuous_pi fun t => continuous_apply _
  let Z := specPair C K N' ∩ {y | y h ≤ δ} ∩ Wᶜ
  have hZ : IsCompact Z := isCompact_spectralNorm.of_isClosed_subset
    ((isClosed_spectralNorm.inter (isClosed_le (continuous_apply h) continuous_const)).inter
      hW.isClosed_compl) (fun y hy => hy.1.1)
  have hZi : IsClosed (π '' Z) := (hZ.image hπ).isClosed
  refine ⟨O ∩ (π '' Z)ᶜ, hO.inter hZi.isOpen_compl, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨k, hk0, hkn, hk⟩ := exists_coeff_gt (fun j => -φ j h) hδ ⟨j₀, by simpa using hδ0⟩
    rw [hprod hP, hprod hP] at hk
    exact ⟨k, hk0, by simpa using hkn, hk⟩
  · rintro ⟨y, ⟨⟨hy, hyh⟩, hyW⟩, hyx⟩
    obtain ⟨j, rfl⟩ := decomposition_fiber hx₀ hP hy hyx
    rw [hsep j hyh, ← hj₀] at hyW
    exact hyW hy₀W
  · rintro x ⟨⟨⟨k, hk0, hkn, hk⟩, hxZ⟩, hx⟩
    obtain ⟨Ω', _, _, _, _, ψ', ρ', φ', hP'⟩ := exists_decomposition hB pb hx
    have hex : ∃ j, ‖φ' j h‖ < δ := by
      by_contra hne
      push Not at hne
      have := coeff_le_of_ge (fun j => -φ' j h) hδ (fun j => by simpa using hne j)
        (k := k) (by simpa using hkn)
      rw [hprod hP', hprod hP'] at this
      linarith
    obtain ⟨j, hj⟩ := hex
    refine ⟨fun t => ‖φ' j t‖, ⟨?_, decomposition_mem hx hP' j⟩, decomposition_restrict hP' j⟩
    by_contra hW'
    exact hxZ ⟨_, ⟨⟨decomposition_mem hx hP' j, hj.le⟩, hW'⟩, decomposition_restrict hP' j⟩

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves

import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselizationMaps
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace EventuallyOnCharts
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem nnnorm_coeff_le_nnnorm_eval₂_groupLaw {K : IntermediateField k Ω} {N : ℕ} {a' a'' : Fin N → Ω} (c : Fin N → K)
    (hG : IsGaussTuple (normValuation Ω) K.val (Fin.append a' a'') 1) (p : MvPolynomial (Fin N) K) (d : Fin N →₀ ℕ) :
    ‖((p.coeff d : K) : Ω)‖₊ ≤
      ‖eval₂ (K.val : K →+* Ω) (fun i => a' i + a'' i + (c i : Ω) * a' i * a'' i) p‖₊ := by
  classical
  let σ : Fin N → MvPolynomial (Fin (N + N)) K := fun i =>
    X (Fin.castAdd N i) + X (Fin.natAdd N i) + C (c i) * X (Fin.castAdd N i) * X (Fin.natAdd N i)
  have hinj : Function.Injective (Fin.castAdd N : Fin N → Fin (N + N)) := Fin.castAdd_injective N N
  have hev : eval₂ (K.val : K →+* Ω) (Fin.append a' a'') (bind₁ σ p) =
      eval₂ (K.val : K →+* Ω) (fun i => a' i + a'' i + (c i : Ω) * a' i * a'' i) p := by
    have := eval₂Hom_bind₁ (K.val : K →+* Ω) (Fin.append a' a'') σ p
    simp only [coe_eval₂Hom] at this
    rw [this]
    congr 1
    funext i
    simp only [σ, eval₂_add, eval₂_mul, eval₂_X, eval₂_C, Fin.append_left, Fin.append_right]
    rfl
  have hnat : ∀ i : Fin N,
      killCompl hinj (X (Fin.natAdd N i) : MvPolynomial (Fin (N + N)) K) = 0 := by
    intro i
    have hn : Fin.natAdd N i ∉ Set.range (Fin.castAdd N : Fin N → Fin (N + N)) := by
      rintro ⟨j, hj⟩
      have := congrArg Fin.val hj
      simp at this
      omega
    rw [killCompl, aeval_X, dif_neg hn]
  have hcast : ∀ i : Fin N,
      killCompl hinj (X (Fin.castAdd N i) : MvPolynomial (Fin (N + N)) K) = X i := by
    intro i
    rw [← rename_X (R := K) (Fin.castAdd N) i, killCompl_rename_app]
  have hk : killCompl hinj (bind₁ σ p) = p := by
    have : (killCompl hinj).comp (bind₁ σ) = AlgHom.id K _ := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [σ, map_add, map_mul, AlgHom.comp_apply, bind₁_X_right, hnat, hcast, killCompl_C,
        mul_zero, add_zero, AlgHom.id_apply]
    exact AlgHom.congr_fun this p
  have h1 := hG.2 (bind₁ σ p) (d.mapDomain (Fin.castAdd N))
  rw [← coeff_killCompl hinj, hk, hev] at h1
  simpa using h1

theorem isGaussTuple_groupLaw_of_isGaussTuple_append {K : IntermediateField k Ω} {N : ℕ} {a' a'' : Fin N → Ω} (c : Fin N → K)
    (hc : ∀ i, ‖(c i : Ω)‖ ≤ 1) (hG : IsGaussTuple (normValuation Ω) K.val (Fin.append a' a'') 1) :
    IsGaussTuple (normValuation Ω) K.val (fun i => a' i + a'' i + (c i : Ω) * a' i * a'' i) 1 := by
  classical
  refine ⟨fun i => ?_, fun p d => ?_⟩
  · have hlow := nnnorm_coeff_le_nnnorm_eval₂_groupLaw c hG (X i) (Finsupp.single i 1)
    rw [coeff_X, eval₂_X] at hlow
    have ha1 : ‖a' i‖ = 1 := by
      have := hG.1 (Fin.castAdd N i)
      rw [Fin.append_left] at this
      change ‖a' i‖₊ = 1 at this
      have := congrArg (fun x : ℝ≥0 => (x : ℝ)) this
      simpa using this
    have ha2 : ‖a'' i‖ = 1 := by
      have := hG.1 (Fin.natAdd N i)
      rw [Fin.append_right] at this
      change ‖a'' i‖₊ = 1 at this
      have := congrArg (fun x : ℝ≥0 => (x : ℝ)) this
      simpa using this
    have hup : ‖a' i + a'' i + (c i : Ω) * a' i * a'' i‖ ≤ 1 := by
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha1.le ha2.le)
      · rw [norm_mul, norm_mul, ha1, ha2, mul_one, mul_one]
        exact hc i
    have hlow' : 1 ≤ ‖a' i + a'' i + (c i : Ω) * a' i * a'' i‖ := by
      have := NNReal.coe_le_coe.2 hlow
      simpa using this
    show ‖a' i + a'' i + (c i : Ω) * a' i * a'' i‖₊ = 1
    ext
    simpa using le_antisymm hup hlow'
  · have := nnnorm_coeff_le_nnnorm_eval₂_groupLaw c hG p d
    simpa using this

end EventuallyOnCharts
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.NextChainParameter
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsChartTowerWithCloseCommutators
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
variable (𝒜 : ValuationAtlas k K v)

theorem exists_chainState_snoc_letter {j0 jt : 𝒜.ι} {m : ℕ} {μ : K} {hμ : μ ∈ 𝒜.R jt} {rm : ℝ≥0} {Y : Finset K} {jc : 𝒜.ι}
    {Pt : (MvPolynomial (Fin m) (𝒜.R jt) →+* F) → (𝒜.R jc →+* F)}
    {Pk : (K →ₐ[k] F) → (Fin m → F) → (K →ₐ[k] F)}
    {U : K → (MvPolynomial (Fin m) (𝒜.R jt) →+* F) → F}
    {Mk : (Fin m → F) → (𝒜.R j0 →+* F) → (𝒜.R j0 →+* F)}
    (hS : ChainState (F := F) 𝒜 j0 jt m μ hμ rm Y jc Pt Pk U Mk)
    (hμ0 : μ ≠ 0) (hμn : ∀ π ∈ 𝒜.centredPoints F jt, ‖π ⟨μ, hμ⟩‖₊ = v μ) (hμρ : v μ ≤ rm)
    (P₀ : K →ₐ[k] F) (hP₀ : IsIsometricPoint v P₀) (s₀ : Fin m → F) (hs₀ : IsGaussPoint (restrictPoint P₀ v.integer) s₀)
    {e' : ℕ} (ℓ : EntireLetter k v F e') {jn : 𝒜.ι} (h0n : 𝒜.R j0 ≤ 𝒜.R jn)
    {ν : K} (hνc : ν ∈ 𝒜.R jc) {T : (MvPolynomial (Fin e') (𝒜.R jc) →+* F) → (𝒜.R jn →+* F)}
    (hT : IsLetterExtension 𝒜 ℓ jn jc ⟨ν, hνc⟩ T) (hνY : ν ∈ Y) (hνμ : ν / μ ∈ 𝒜.R jt)
    (w : Fin e' → Fin m → ℤ) (Y' : Finset K)
    (hY' : ∀ x ∈ Y', x ∈ Y ∧ x ∈ 𝒜.R jn ∧ UnitDescendsToChart ℓ (𝒜.R jc) x ν)
    (mℓ : (Fin e' → F) → (𝒜.R j0 →+* F) → (𝒜.R j0 →+* F))
    (hm : ∀ ρ : ℝ≥0, ρ * rm ≤ 1 → ∀ π ∈ 𝒜.centredPoints F jc, ∀ s' : Fin e' → F, (∀ a, ‖s' a‖₊ ≤ ρ) →
      mℓ s' (π.comp (Subring.inclusion hS.h0c)) =
        (T (evalPoint π fun a => π ⟨ν, hνc⟩ * s' a)).comp (Subring.inclusion h0n)) :
    ∃ Pt' U', ChainState (F := F) 𝒜 j0 jt m μ hμ rm Y' jn Pt' (fun P s => ℓ.act (Pk P s) fun i => ∑ l, ((w i l : ℤ) : F) * s l) U'
      (fun s Q => mℓ (fun i => ∑ l, ((w i l : ℤ) : F) * s l) (Mk s Q)) := by
  classical
  obtain ⟨hνt, hνc', hUν, hUνe⟩ := hS.unit ν hνY
  obtain ⟨aU, haU⟩ := hUν
  set r : 𝒜.R jt := ⟨ν / μ, hνμ⟩ with hr
  set p := nextParameter 𝒜 r (U ν) w with hpdef
  have hp : ∀ i, IsHenselianFunctionWithResidue (extendedMaximalIdeal v (𝒜.R jt) m) (fun π => p π i)
      (C r * aU * ∑ l, ((w i l : ℤ) : MvPolynomial (Fin m) (𝒜.R jt)) * X l) :=
    fun i => isHenselianFunctionWithResidue_mul (isHenselianFunctionWithResidue_mul (isHenselianFunctionWithResidue_apply _) haU) (isHenselianFunctionWithResidue_apply _)
  have hΞ := isHenselianMap_evalPoint v (𝒜.R_le jc) hS.hmap p _ hp
  have hTm : IsHenselianMap (F := F) (extendedMaximalIdeal v (𝒜.R jc) e') (ExtensionTransfer.ltOneIdeal v (𝒜.R jn) (𝒜.R_le jn)) C (RingHom.id _) T := by
    obtain ⟨⟨τ, h1, h2, h3⟩, -, -⟩ := hT
    exact ⟨τ, h1, fun b hb => h2 b hb, fun c => h3 c⟩
  have hpe : ∀ (π' : 𝒜.R jt →+* F) (s : Fin m → F),
      IsAdmissiblePoint (extendedMaximalIdeal v (𝒜.R jt) m) (evalPoint π' fun l => π' ⟨μ, hμ⟩ * s l) →
      p (evalPoint π' fun l => π' ⟨μ, hμ⟩ * s l) =
        fun i => Pt (evalPoint π' fun l => π' ⟨μ, hμ⟩ * s l) ⟨ν, hνc⟩ * ∑ l, ((w i l : ℤ) : F) * s l :=
    fun π' s hadm => nextParameter_evalPoint_mul_eq 𝒜 hμ hμ0 hνt hνc hνμ Pt (U ν) w π' s (hUνe _ hadm)
  have hadmP : ∀ P, IsIsometricPoint v P → ∀ s : Fin m → F, (∀ l, ‖s l‖ ≤ 1) →
      IsAdmissiblePoint (extendedMaximalIdeal v (𝒜.R jt) m) (evalPoint (restrictPoint P (𝒜.R jt)) fun l => P μ * s l) := fun P hP s hs =>
    ExtensionTransfer.isAdmissiblePoint_evalPoint_of_mem_centredPoints 𝒜 (ExtensionTransfer.restrictPoint_mem_centredPoints 𝒜 hP jt) _ fun l => by
      rw [norm_mul]; exact mul_le_one₀ (ExtensionTransfer.norm_restrictPoint_le_one hP _ (𝒜.R_le jt) ⟨μ, hμ⟩) (norm_nonneg _) (hs l)
  have hlin : ∀ s : Fin m → F, (∀ l, ‖s l‖ ≤ 1) → ∀ i, ‖∑ l, ((w i l : ℤ) : F) * s l‖ ≤ 1 :=
    fun s hs i => norm_intLinearCombination_le_one w s hs i
  have hisoP : ∀ P s, IsIsometricPoint v P → (∀ l, ‖s l‖ ≤ 1) →
      T (evalPoint (Pt (evalPoint (restrictPoint P (𝒜.R jt)) fun l => P μ * s l)) (p (evalPoint (restrictPoint P (𝒜.R jt)) fun l => P μ * s l)))
        = restrictPoint (ℓ.act (Pk P s) fun i => ∑ l, ((w i l : ℤ) : F) * s l) (𝒜.R jn) := by
    intro P s hP hs
    obtain ⟨hiso, heq⟩ := hS.iso P s hP hs
    have h1 : p (evalPoint (restrictPoint P (𝒜.R jt)) fun l => P μ * s l) =
        fun i => Pt (evalPoint (restrictPoint P (𝒜.R jt)) fun l => P μ * s l) ⟨ν, hνc⟩ * ∑ l, ((w i l : ℤ) : F) * s l :=
      hpe (restrictPoint P (𝒜.R jt)) s (hadmP P hP s hs)
    rw [h1, heq]
    exact hT.2.2 (Pk P s) _ hiso (hlin s hs)
  have hL : ∀ x ∈ Y', ∃ (c : 𝒜.R jc) (f' : (MvPolynomial (Fin e') (𝒜.R jc) →+* F) → F),
      IsHenselianFunctionWithResidue (extendedMaximalIdeal v (𝒜.R jc) e') f' 0 ∧ ∀ (P : K →ₐ[k] F) (s : Fin e' → F), IsIsometricPoint v P → (∀ l, ‖s l‖ ≤ 1) →
        ℓ.act P s x = P x * (restrictPoint P (𝒜.R jc) c + f' (evalPoint (restrictPoint P (𝒜.R jc)) fun l => P ν * s l)) :=
    fun x hx => exists_act_eq_mul_add_of_unitDescendsToChart (hY' x hx).2.2
  choose! cx fx hfx hfxe using hL
  refine ⟨fun π => T (evalPoint (Pt π) (p π)),
    fun x π => U x π * (Pt π (cx x) + fx x (evalPoint (Pt π) (p π))), ?_⟩
  exact {
    h0c := h0n
    h0t := hS.h0t
    hmap := isHenselianMap_comp hΞ hTm
    pts := fun π hπ σ hσ => by
      have hadm := ExtensionTransfer.isAdmissiblePoint_evalPoint_of_mem_centredPoints 𝒜 hπ σ hσ
      refine hT.2.1 _ (hS.pts π hπ σ hσ) _ fun i => ?_
      simp only [hpdef, nextParameter]
      rw [norm_mul, norm_mul]
      refine mul_le_one₀ (mul_le_one₀ ?_ (norm_nonneg _) (norm_sub_lt_one_and_norm_le_one haU _ hadm).2) (norm_nonneg _) ?_
      · simpa [evalPoint] using (hπ.2.1 r).1
      · have : (evalPoint π σ) (∑ l, ((w i l : ℤ) : MvPolynomial (Fin m) (𝒜.R jt)) * X l) =
            ∑ l, ((w i l : ℤ) : F) * σ l := by
          simp only [map_sum, map_mul, map_intCast, evalPoint, eval₂Hom_X']
        rw [this]; exact norm_intLinearCombination_le_one w σ hσ i
    iso := fun P s hP hs => ⟨ExtensionTransfer.isIsometricPoint_act ℓ (hS.iso P s hP hs).1 (hlin s hs), hisoP P s hP hs⟩
    unit := fun x hx => by
      obtain ⟨hxY, hxn, -⟩ := hY' x hx
      obtain ⟨hxt, hxc, hUx, hUxe⟩ := hS.unit x hxY
      have hU' : IsHenselianFunction (extendedMaximalIdeal v (𝒜.R jt) m) (fun π => U x π * (Pt π (cx x) + fx x (evalPoint (Pt π) (p π)))) :=
        isHenselianFunction_mul hUx (isHenselianFunction_add (isHenselianFunction_apply_of_isHenselianMap hS.hmap _) (isHenselianFunction_comp_of_isHenselianMap hΞ ⟨0, hfx x hx⟩))
      refine ⟨hxt, hxn, hU', ?_⟩
      have hf1 : IsHenselianFunction (extendedMaximalIdeal v (𝒜.R jt) m) (fun π => T (evalPoint (Pt π) (p π)) ⟨x, hxn⟩) :=
        isHenselianFunction_apply_of_isHenselianMap (isHenselianMap_comp hΞ hTm) _
      have hf2 : IsHenselianFunction (extendedMaximalIdeal v (𝒜.R jt) m)
          (fun π => π (C ⟨x, hxt⟩) * (U x π * (Pt π (cx x) + fx x (evalPoint (Pt π) (p π))))) :=
        isHenselianFunction_mul ⟨_, isHenselianFunctionWithResidue_apply _⟩ hU'
      obtain ⟨had0, hinj⟩ := ExtensionTransfer.isAdmissiblePoint_and_injective_evalPoint_mul 𝒜 hP₀ hs₀ jt ⟨μ, hμ⟩ hμ0
      refine isHenselianFunction_eq_of_eq_at_injective v (𝒜.R jt) (𝒜.R_le jt) (𝒜.normal jt) hf1 hf2 _ had0 hinj ?_
      have hs1 : ∀ l, ‖s₀ l‖ ≤ 1 := hs₀.1
      obtain ⟨hiso, heq⟩ := hS.iso P₀ s₀ hP₀ hs1
      have e1 := hisoP P₀ s₀ hP₀ hs1
      have e2 := hUxe _ (hadmP P₀ hP₀ s₀ hs1)
      have e3 : p (evalPoint (restrictPoint P₀ (𝒜.R jt)) fun l => P₀ μ * s₀ l) =
          fun i => Pt (evalPoint (restrictPoint P₀ (𝒜.R jt)) fun l => P₀ μ * s₀ l) ⟨ν, hνc⟩ * ∑ l, ((w i l : ℤ) : F) * s₀ l :=
        hpe (restrictPoint P₀ (𝒜.R jt)) s₀ (hadmP P₀ hP₀ s₀ hs1)
      have key : T (evalPoint (Pt (evalPoint (restrictPoint P₀ (𝒜.R jt)) fun l => P₀ μ * s₀ l))
            (p (evalPoint (restrictPoint P₀ (𝒜.R jt)) fun l => P₀ μ * s₀ l))) ⟨x, hxn⟩ =
          (evalPoint (restrictPoint P₀ (𝒜.R jt)) fun l => P₀ μ * s₀ l) (C ⟨x, hxt⟩) *
            (U x (evalPoint (restrictPoint P₀ (𝒜.R jt)) fun l => P₀ μ * s₀ l) *
              (Pt (evalPoint (restrictPoint P₀ (𝒜.R jt)) fun l => P₀ μ * s₀ l) (cx x) +
                fx x (evalPoint (Pt (evalPoint (restrictPoint P₀ (𝒜.R jt)) fun l => P₀ μ * s₀ l))
                  (p (evalPoint (restrictPoint P₀ (𝒜.R jt)) fun l => P₀ μ * s₀ l))))) := by
        rw [e1, ← mul_assoc, ← e2, e3, heq]
        exact hfxe x hx (Pk P₀ s₀) _ hiso (hlin s₀ hs1)
      exact key
    real := fun ρ hρ π hπ s hs => by
      have hμρ' : ρ * v μ ≤ 1 := (mul_le_mul_of_nonneg_left hμρ ρ.2).trans hρ
      have hσ : ∀ l, ‖π ⟨μ, hμ⟩ * s l‖ ≤ 1 := fun l => by
        rw [norm_mul]
        have h1 : ‖π ⟨μ, hμ⟩‖ = v μ := by rw [← coe_nnnorm, hμn π hπ]
        have h2 : ‖s l‖ ≤ ρ := by exact_mod_cast hs l
        calc ‖π ⟨μ, hμ⟩‖ * ‖s l‖ ≤ v μ * ρ := by
              rw [h1]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
          _ ≤ 1 := by rw [mul_comm]; exact_mod_cast hμρ'
      have hadm := ExtensionTransfer.isAdmissiblePoint_evalPoint_of_mem_centredPoints 𝒜 hπ _ hσ
      show mℓ _ (Mk s _) = (T (evalPoint (Pt (evalPoint π _)) (p (evalPoint π _)))).comp _
      rw [hS.real ρ hρ π hπ s hs, hm ρ hρ _ (hS.pts π hπ _ hσ) _ (fun a => nnnorm_intLinearCombination_le w s ρ hs a),
        hpe π s hadm] }

end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsChartTowerWithCloseCommutators

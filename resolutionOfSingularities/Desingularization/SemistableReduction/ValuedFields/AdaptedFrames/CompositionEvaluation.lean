import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.AutomorphismMap
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.ReductionData
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.AutomorphismNormalization
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
open MvPowerSeries

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def eval (σ : Fin j → series j P) (z : Fin j → P) : Fin j → P := fun m => evalAt z (σ m)

lemma comp_comp_apply [CompleteSpace P] {τ σ : Fin j → series j P} (hτ : IsAutomorphism τ) (hσ : IsAutomorphism σ) {f : series j P}
    (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded f) : comparison τ (comparison σ f) = comparison (fun m => comparison τ (σ m)) f := by
  obtain ⟨ρ1, h10, h11, ha1⟩ := isAdmissible_of_isAutomorphism hτ
  obtain ⟨ρ2, h20, h21, ha2⟩ := isAdmissible_of_isAutomorphism hσ
  exact comp_comp (isAdmissible_mono ha1 (le_max_left ρ1 ρ2)) (isAdmissible_mono ha2 (le_max_right ρ1 ρ2))
    (le_max_of_le_left h10) (max_lt h11 h21) hf

lemma eval_comp [CompleteSpace P] {σ : Fin j → series j P} (hσ : IsAutomorphism σ) {z : Fin j → P} (hz : IsInDomain z)
    {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded f) : evalAt z (comparison σ f) = evalAt (eval σ z) f := by
  obtain ⟨ρ1, h10, h11, ha1⟩ := isAdmissible_of_isAutomorphism hσ
  obtain ⟨ρ2, h20, h21, ha2⟩ := exists_radius hz
  exact evalAt_comp (isAdmissible_mono ha1 (le_max_left ρ1 ρ2)) (le_max_of_le_left h10) (max_lt h11 h21)
    (fun m => (ha2 m).trans (le_max_right _ _)) hf

lemma eval_mem_domain [CompleteSpace P] {σ : Fin j → series j P} (hσ : IsAutomorphism σ) {z : Fin j → P} (hz : IsInDomain z) : IsInDomain (eval σ z) := by
  obtain ⟨ρ1, h10, h11, ha1⟩ := isAdmissible_of_isAutomorphism hσ
  obtain ⟨ρ2, h20, h21, ha2⟩ := exists_radius hz
  intro m
  exact lt_of_le_of_lt (norm_evalAt_le (isAdmissible_mono ha1 (le_max_left ρ1 ρ2)) (le_max_of_le_left h10)
    (max_lt h11 h21).le (fun m => (ha2 m).trans (le_max_right _ _)) m) (max_lt h11 h21)

lemma eval_eval [CompleteSpace P] {σ τ : Fin j → series j P} (hσ : IsAutomorphism σ) (h : ∀ m, comparison σ (τ m) = X m)
    (hτ : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (τ m)) {z : Fin j → P} (hz : IsInDomain z) : eval τ (eval σ z) = z := by
  funext m
  show evalAt (eval σ z) (τ m) = z m
  rw [← eval_comp hσ hz (hτ m), h m, eval_X]

lemma evalAt_map_symm [CompleteSpace P] (g gi : P →+* P) (hgi : ∀ x, gi (g x) = x)
    (hgs : ∀ x, ‖gi x‖ = ‖x‖) (hg : ∀ x, ‖g x‖ = ‖x‖) {a : Fin j → P}
    (ha : IsInDomain a) {F : series j P} (hF : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded F) :
    evalAt a (map gi F) = gi (evalAt (fun i => g (a i)) F) := by
  have hc : Continuous gi := (AddMonoidHomClass.isometry_of_norm gi hgs).continuous
  have hga : ∀ m, ‖(fun i => g (a i)) m‖ < 1 := fun m => by simpa [hg] using ha m
  unfold evalAt
  rw [show (∑' I, coeff I F * I.prod fun m e => (fun i => g (a i)) m ^ e) =
    ∑' I, coeff I F * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (fun i => g (a i)) I from rfl, (summable_eval hga hF).map_tsum gi hc]
  congr 1; funext I
  simp [coeff_map, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Finsupp.prod, map_prod, map_pow, hgi]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P]
    [IsUltrametricDist P] [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}

theorem isDeckTransformation_conj
    (S : ChartPredatum p ι t j) (hj : j ≤ n) (hP : LargeAction k P) (g : P ≃ₐ[k] P) (hg : ∀ x, ‖g x‖ = ‖x‖)
    (τ τinv : Fin j → series j P) (hτ : IsAutomorphism τ) (hτinv : IsAutomorphism τinv) (hτ0 : ∀ m, constantCoeff (τ m) = 0)
    (h1 : ∀ m, comparison τ (τinv m) = X m) (h2 : ∀ m, comparison τinv (τ m) = X m)
    (hβb : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (beta S hj m))
    (hβ : ∀ m, comparison τ (beta S hj m) = map (g : P →+* P) (beta S hj m))
    (hB : ∀ a₀, IsInDomain a₀ → ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → S.M),
        blockBound S hj (fun m => evalAt (fun i => g (a₀ i)) (τ m)) (fun s => g (c s)) h = blockBound S hj a₀ c h)
    (δ₁ : Fin j → series j P) (hδ : IsDeckTransformation S hj δ₁)
    (hsame : ∀ a, IsInDomain a → IsInSameBlock S hj a fun m => evalAt a (δ₁ m))
    (hW1 : ∀ (r : ℕ) (c : Fin r → series j P), (∀ s, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (c s)) → ∀ h : Fin r → S.M,
        chartWeight S hj c h = ⨆ a : {a : Fin j → P // IsInDomain a}, blockBound S hj a.1 (fun s => evalAt a.1 (c s)) h) :
    IsDeckTransformation S hj (fun m => map (g.symm : P →+* P) (comparison τ (comparison δ₁ (τinv m)))) := by
  have := completeSpace_of_sphericallyComplete hP.sph
  have hgs : ∀ x, ‖g.symm x‖ = ‖x‖ := fun x => by rw [← hg (g.symm x), AlgEquiv.apply_symm_apply]
  set T : Fin j → series j P := fun m => comparison τ (comparison δ₁ (τinv m)) with hT
  have hTa : IsAutomorphism T := isAutomorphism_comp hτ (isAutomorphism_comp hδ.1 hτinv)
  have hTb : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (T m) := fun m => (hTa.1 m).1.isBounded
  set δ' : Fin j → series j P := fun m => map (g.symm : P →+* P) (T m) with hδ'
  have hδa : IsAutomorphism δ' := isAutomorphism_map (g.symm : P →+* P) hgs hTa
  have hbd : ∀ {σ : Fin j → series j P}, IsAutomorphism σ → ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (σ m) := fun h m => (h.1 m).1.isBounded
  have hpt : ∀ a, IsInDomain a → eval δ' a = fun m => g.symm (eval τinv (eval δ₁ (eval τ (fun i => g (a i)))) m) := by
    intro a ha
    have hga : IsInDomain (fun i => g (a i)) := fun m => by rw [hg]; exact ha m
    funext m
    show evalAt a (map (g.symm : P →+* P) (T m)) = _
    rw [evalAt_map_symm (g : P →+* P) (g.symm : P →+* P) (fun x => by simp) hgs hg ha (hTb m)]
    show g.symm (evalAt (fun i => g (a i)) (comparison τ (comparison δ₁ (τinv m)))) = _
    rw [eval_comp hτ hga ((isAutomorphism_comp hδ.1 hτinv).1 m).1.isBounded, eval_comp hδ.1 (eval_mem_domain hτ hga) (hbd hτinv m)]
    rfl
  have hβpart : ∀ m, comparison δ' (beta S hj m) = beta S hj m := by
    intro m
    obtain ⟨ρ, hρ0, hρ1, hadm⟩ := isAdmissible_of_isAutomorphism hδa
    have hmg : ∀ F : series j P, map (g : P →+* P) (map (g.symm : P →+* P) F) = F := fun F => by
      ext I; simp [coeff_map]
    have e1 : map (g : P →+* P) (comparison δ' (beta S hj m)) = map (g : P →+* P) (beta S hj m) := by
      rw [map_comp (g : P →+* P) hg hadm hρ0 hρ1 (hβb m)]
      have hTT : (fun l => map (g : P →+* P) (δ' l)) = T := funext fun l => hmg (T l)
      rw [hTT, ← hβ m, comp_comp_apply hTa hτ (hβb m)]
      have hD : ∀ l, comparison T (τ l) = comparison τ (δ₁ l) := by
        intro l
        have hTeq : T = fun m => comparison (fun l => comparison τ (δ₁ l)) (τinv m) :=
          funext fun m => comp_comp_apply hτ hδ.1 (hbd hτinv m)
        rw [hTeq, ← comp_comp_apply (isAutomorphism_comp hτ hδ.1) hτinv (hbd hτ l), h2 l, comp_X]
      rw [show (fun l => comparison T (τ l)) = fun l => comparison τ (δ₁ l) from funext hD,
        ← comp_comp_apply hτ hδ.1 (hβb m), hδ.2.1 m]
    ext I
    have := congrArg (coeff I) e1
    simp only [coeff_map] at this
    exact g.injective this
  have hkey : ∀ a, IsInDomain a → ∀ (r : ℕ) (x : Fin r → P) (h : Fin r → S.M),
      blockBound S hj a x h = blockBound S hj (eval δ' a) x h := by
    intro a ha r x h
    have hga : IsInDomain (fun i => g (a i)) := fun m => by rw [hg]; exact ha m
    have hb : IsInDomain (eval τ (fun i => g (a i))) := eval_mem_domain hτ hga
    have hw : IsInDomain (eval δ₁ (eval τ (fun i => g (a i)))) := eval_mem_domain hδ.1 hb
    have hga' : (fun i => g (eval δ' a i)) = eval τinv (eval δ₁ (eval τ (fun i => g (a i)))) := by
      rw [hpt a ha]; funext i; simp
    have hb' : eval τ (fun i => g (eval δ' a i)) = eval δ₁ (eval τ (fun i => g (a i))) := by
      rw [hga', eval_eval hτinv h2 (hbd hτ) hw]
    have ha' : IsInDomain (eval δ' a) := eval_mem_domain hδa ha
    calc blockBound S hj a x h = blockBound S hj (eval τ (fun i => g (a i))) (fun s => g (x s)) h :=
          (hB a ha r x h).symm
      _ = blockBound S hj (eval δ₁ (eval τ (fun i => g (a i)))) (fun s => g (x s)) h :=
          (hsame _ hb).2 r _ h
      _ = blockBound S hj (eval τ (fun i => g (eval δ' a i))) (fun s => g (x s)) h := by rw [hb']
      _ = blockBound S hj (eval δ' a) x h := hB _ ha' r x h
  have hsurj : Function.Surjective (fun a : {a : Fin j → P // IsInDomain a} =>
      (⟨eval δ' a.1, eval_mem_domain hδa a.2⟩ : {a : Fin j → P // IsInDomain a})) := by
    rintro ⟨b₀, hb₀⟩
    obtain ⟨ε, hε, hε1, hε2⟩ := isAutomorphism_inv hδ.1
    have hgb : IsInDomain (fun i => g (b₀ i)) := fun m => by rw [hg]; exact hb₀ m
    have hy : IsInDomain (eval τ (fun i => g (b₀ i))) := eval_mem_domain hτ hgb
    have hw : IsInDomain (eval ε (eval τ (fun i => g (b₀ i)))) := eval_mem_domain hε hy
    have hu : IsInDomain (eval τinv (eval ε (eval τ (fun i => g (b₀ i))))) := eval_mem_domain hτinv hw
    have ha : IsInDomain (fun i => g.symm (eval τinv (eval ε (eval τ (fun i => g (b₀ i)))) i)) := fun m => by
      rw [hgs]; exact hu m
    refine ⟨⟨_, ha⟩, Subtype.ext ?_⟩
    show eval δ' _ = b₀
    rw [hpt _ ha]
    have e1 : (fun i => g (g.symm (eval τinv (eval ε (eval τ (fun i => g (b₀ i)))) i))) =
        eval τinv (eval ε (eval τ (fun i => g (b₀ i)))) := by funext i; simp
    rw [e1, eval_eval hτinv h2 (hbd hτ) hw, eval_eval hε hε2 (hbd hδ.1) hy, eval_eval hτ h1 (hbd hτinv) hgb]
    funext m; simp
  refine ⟨hδa, hβpart, ?_⟩
  intro r c h hc
  obtain ⟨ρ, hρ0, hρ1, hadm⟩ := isAdmissible_of_isAutomorphism hδa
  have hc' : ∀ s, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (comparison δ' (c s)) := fun s => hasBoundedCoeffs_comp hadm hρ0 hρ1.le (hc s)
  rw [hW1 r _ hc' h, hW1 r c hc h]
  have hL : ∀ a : {a : Fin j → P // IsInDomain a},
      blockBound S hj a.1 (fun s => evalAt a.1 (comparison δ' (c s))) h =
      (fun b : {a : Fin j → P // IsInDomain a} => blockBound S hj b.1 (fun s => evalAt b.1 (c s)) h)
        ⟨eval δ' a.1, eval_mem_domain hδa a.2⟩ := by
    intro a
    have e : (fun s => evalAt a.1 (comparison δ' (c s))) = fun s => evalAt (eval δ' a.1) (c s) :=
      funext fun s => eval_comp hδa a.2 (hc s)
    rw [e, hkey a.1 a.2]
  rw [iSup_congr hL]
  exact congrArg sSup (hsurj.range_comp (fun b : {a : Fin j → P // IsInDomain a} =>
    blockBound S hj b.1 (fun s => evalAt b.1 (c s)) h))

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.AutomorphismNormalization

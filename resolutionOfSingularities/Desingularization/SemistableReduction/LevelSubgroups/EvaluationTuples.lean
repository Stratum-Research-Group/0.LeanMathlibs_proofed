import Desingularization.BoundedPowerSeries.IsometryMap
import Desingularization.SemistableReduction.OrthonormalFrames.FramedDatum
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.CloseSubgroup
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AffinoidFrames
open MvPowerSeries

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def evalTuple (σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (z : Fin j → P) : Fin j → P := fun m => Desingularization.NonarchimedeanAnalysis.evalTsum z (σ m)

lemma subst_subst [CompleteSpace P] {τ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ f) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (σ m)) f := by
  obtain ⟨ρ1, h10, h11, ha1⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hτ
  obtain ⟨ρ2, h20, h21, ha2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hσ
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le ha1 (le_max_left ρ1 ρ2)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le ha2 (le_max_right ρ1 ρ2))
    (le_max_of_le_left h10) (max_lt h11 h21) hf

lemma evalAt_subst [CompleteSpace P] {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) {z : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.evalTsum z (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ f) = Desingularization.NonarchimedeanAnalysis.evalTsum (evalTuple σ z) f := by
  obtain ⟨ρ1, h10, h11, ha1⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hσ
  obtain ⟨ρ2, h20, h21, ha2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hz
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le ha1 (le_max_left ρ1 ρ2)) (le_max_of_le_left h10) (max_lt h11 h21)
    (fun m => (ha2 m).trans (le_max_right _ _)) hf

lemma evalTuple_mem_openUnitPolydisc [CompleteSpace P] {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) {z : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (evalTuple σ z) := by
  obtain ⟨ρ1, h10, h11, ha1⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hσ
  obtain ⟨ρ2, h20, h21, ha2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hz
  intro m
  exact lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_apply_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le ha1 (le_max_left ρ1 ρ2)) (le_max_of_le_left h10)
    (max_lt h11 h21).le (fun m => (ha2 m).trans (le_max_right _ _)) m) (max_lt h11 h21)

lemma evalTuple_evalTuple_eq_self [CompleteSpace P] {σ τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) (h : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (τ m) = X m)
    (hτ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (τ m)) {z : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) : evalTuple τ (evalTuple σ z) = z := by
  funext m
  show Desingularization.NonarchimedeanAnalysis.evalTsum (evalTuple σ z) (τ m) = z m
  rw [← evalAt_subst hσ hz (hτ m), h m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]

lemma evalAt_map_of_isometry [CompleteSpace P] (g gi : P →+* P) (hgi : ∀ x, gi (g x) = x)
    (hgs : ∀ x, ‖gi x‖ = ‖x‖) (hg : ∀ x, ‖g x‖ = ‖x‖) {a : Fin j → P}
    (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a (map gi F) = gi (Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (a i)) F) := by
  have hc : Continuous gi := (AddMonoidHomClass.isometry_of_norm gi hgs).continuous
  have hga : ∀ m, ‖(fun i => g (a i)) m‖ < 1 := fun m => by simpa [hg] using ha m
  unfold Desingularization.NonarchimedeanAnalysis.evalTsum
  rw [show (∑' I, coeff I F * I.prod fun m e => (fun i => g (a i)) m ^ e) =
    ∑' I, coeff I F * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun i => g (a i)) I from rfl, (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hga hF).map_tsum gi hc]
  congr 1; funext I
  simp [coeff_map, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, map_prod, map_pow, hgi]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P]
    [IsUltrametricDist P] [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}

theorem isDeckTransformation_conj
    (S : PowerSeriesModel p ι t j) (hj : j ≤ n) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (g : P ≃ₐ[k] P) (hg : ∀ x, ‖g x‖ = ‖x‖)
    (τ τinv : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hτinv : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τinv) (hτ0 : ∀ m, constantCoeff (τ m) = 0)
    (h1 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (τinv m) = X m) (h2 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τinv (τ m) = X m)
    (hβb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseMap S hj m))
    (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (baseMap S hj m) = map (g : P →+* P) (baseMap S hj m))
    (hB : ∀ a₀, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀ → ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → S.M),
        fiberCombinationSupNorm S hj (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (a₀ i)) (τ m)) (fun s => g (c s)) h = fiberCombinationSupNorm S hj a₀ c h)
    (δ₁ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hδ : IsDeckTransformation S hj δ₁)
    (hsame : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → HasSameFiberSupNorms S hj a fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (δ₁ m))
    (hW1 : ∀ (r : ℕ) (c : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), (∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c s)) → ∀ h : Fin r → S.M,
        tensorSupNorm S hj c h = ⨆ a : {a : Fin j → P // Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a}, fiberCombinationSupNorm S hj a.1 (fun s => Desingularization.NonarchimedeanAnalysis.evalTsum a.1 (c s)) h) :
    IsDeckTransformation S hj (fun m => map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₁ (τinv m)))) := by
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  have hgs : ∀ x, ‖g.symm x‖ = ‖x‖ := fun x => by rw [← hg (g.symm x), AlgEquiv.apply_symm_apply]
  set T : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₁ (τinv m)) with hT
  have hTa : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism T := Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.isPolydiscAutomorphism_comp hτ (Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.isPolydiscAutomorphism_comp hδ.1 hτinv)
  have hTb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T m) := fun m => (hTa.1 m).1.hasBoundedCoeffs
  set δ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => map (g.symm : P →+* P) (T m) with hδ'
  have hδa : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ' := Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.isPolydiscAutomorphism_map (g.symm : P →+* P) hgs hTa
  have hbd : ∀ {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}, Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ → ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (σ m) := fun h m => (h.1 m).1.hasBoundedCoeffs
  have hpt : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → evalTuple δ' a = fun m => g.symm (evalTuple τinv (evalTuple δ₁ (evalTuple τ (fun i => g (a i)))) m) := by
    intro a ha
    have hga : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun i => g (a i)) := fun m => by rw [hg]; exact ha m
    funext m
    show Desingularization.NonarchimedeanAnalysis.evalTsum a (map (g.symm : P →+* P) (T m)) = _
    rw [evalAt_map_of_isometry (g : P →+* P) (g.symm : P →+* P) (fun x => by simp) hgs hg ha (hTb m)]
    show g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (a i)) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₁ (τinv m)))) = _
    rw [evalAt_subst hτ hga ((Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.isPolydiscAutomorphism_comp hδ.1 hτinv).1 m).1.hasBoundedCoeffs, evalAt_subst hδ.1 (evalTuple_mem_openUnitPolydisc hτ hga) (hbd hτinv m)]
    rfl
  have hβpart : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ' (baseMap S hj m) = baseMap S hj m := by
    intro m
    obtain ⟨ρ, hρ0, hρ1, hadm⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hδa
    have hmg : ∀ F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, map (g : P →+* P) (map (g.symm : P →+* P) F) = F := fun F => by
      ext I; simp [coeff_map]
    have e1 : map (g : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ' (baseMap S hj m)) = map (g : P →+* P) (baseMap S hj m) := by
      rw [Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.map_comp (g : P →+* P) hg hadm hρ0 hρ1 (hβb m)]
      have hTT : (fun l => map (g : P →+* P) (δ' l)) = T := funext fun l => hmg (T l)
      rw [hTT, ← hβ m, subst_subst hTa hτ (hβb m)]
      have hD : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.comp T (τ l) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (δ₁ l) := by
        intro l
        have hTeq : T = fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (δ₁ l)) (τinv m) :=
          funext fun m => subst_subst hτ hδ.1 (hbd hτinv m)
        rw [hTeq, ← subst_subst (Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.isPolydiscAutomorphism_comp hτ hδ.1) hτinv (hbd hτ l), h2 l, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]
      rw [show (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp T (τ l)) = fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (δ₁ l) from funext hD,
        ← subst_subst hτ hδ.1 (hβb m), hδ.2.1 m]
    ext I
    have := congrArg (coeff I) e1
    simp only [coeff_map] at this
    exact g.injective this
  have hkey : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → ∀ (r : ℕ) (x : Fin r → P) (h : Fin r → S.M),
      fiberCombinationSupNorm S hj a x h = fiberCombinationSupNorm S hj (evalTuple δ' a) x h := by
    intro a ha r x h
    have hga : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun i => g (a i)) := fun m => by rw [hg]; exact ha m
    have hb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (evalTuple τ (fun i => g (a i))) := evalTuple_mem_openUnitPolydisc hτ hga
    have hw : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (evalTuple δ₁ (evalTuple τ (fun i => g (a i)))) := evalTuple_mem_openUnitPolydisc hδ.1 hb
    have hga' : (fun i => g (evalTuple δ' a i)) = evalTuple τinv (evalTuple δ₁ (evalTuple τ (fun i => g (a i)))) := by
      rw [hpt a ha]; funext i; simp
    have hb' : evalTuple τ (fun i => g (evalTuple δ' a i)) = evalTuple δ₁ (evalTuple τ (fun i => g (a i))) := by
      rw [hga', evalTuple_evalTuple_eq_self hτinv h2 (hbd hτ) hw]
    have ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (evalTuple δ' a) := evalTuple_mem_openUnitPolydisc hδa ha
    calc fiberCombinationSupNorm S hj a x h = fiberCombinationSupNorm S hj (evalTuple τ (fun i => g (a i))) (fun s => g (x s)) h :=
          (hB a ha r x h).symm
      _ = fiberCombinationSupNorm S hj (evalTuple δ₁ (evalTuple τ (fun i => g (a i)))) (fun s => g (x s)) h :=
          (hsame _ hb).2 r _ h
      _ = fiberCombinationSupNorm S hj (evalTuple τ (fun i => g (evalTuple δ' a i))) (fun s => g (x s)) h := by rw [hb']
      _ = fiberCombinationSupNorm S hj (evalTuple δ' a) x h := hB _ ha' r x h
  have hsurj : Function.Surjective (fun a : {a : Fin j → P // Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a} =>
      (⟨evalTuple δ' a.1, evalTuple_mem_openUnitPolydisc hδa a.2⟩ : {a : Fin j → P // Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a})) := by
    rintro ⟨b₀, hb₀⟩
    obtain ⟨ε, hε, hε1, hε2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hδ.1
    have hgb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun i => g (b₀ i)) := fun m => by rw [hg]; exact hb₀ m
    have hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (evalTuple τ (fun i => g (b₀ i))) := evalTuple_mem_openUnitPolydisc hτ hgb
    have hw : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (evalTuple ε (evalTuple τ (fun i => g (b₀ i)))) := evalTuple_mem_openUnitPolydisc hε hy
    have hu : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (evalTuple τinv (evalTuple ε (evalTuple τ (fun i => g (b₀ i))))) := evalTuple_mem_openUnitPolydisc hτinv hw
    have ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun i => g.symm (evalTuple τinv (evalTuple ε (evalTuple τ (fun i => g (b₀ i)))) i)) := fun m => by
      rw [hgs]; exact hu m
    refine ⟨⟨_, ha⟩, Subtype.ext ?_⟩
    show evalTuple δ' _ = b₀
    rw [hpt _ ha]
    have e1 : (fun i => g (g.symm (evalTuple τinv (evalTuple ε (evalTuple τ (fun i => g (b₀ i)))) i))) =
        evalTuple τinv (evalTuple ε (evalTuple τ (fun i => g (b₀ i)))) := by funext i; simp
    rw [e1, evalTuple_evalTuple_eq_self hτinv h2 (hbd hτ) hw, evalTuple_evalTuple_eq_self hε hε2 (hbd hδ.1) hy, evalTuple_evalTuple_eq_self hτ h1 (hbd hτinv) hgb]
    funext m; simp
  refine ⟨hδa, hβpart, ?_⟩
  intro r c h hc
  obtain ⟨ρ, hρ0, hρ1, hadm⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hδa
  have hc' : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ' (c s)) := fun s => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hadm hρ0 hρ1.le (hc s)
  rw [hW1 r _ hc' h, hW1 r c hc h]
  have hL : ∀ a : {a : Fin j → P // Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a},
      fiberCombinationSupNorm S hj a.1 (fun s => Desingularization.NonarchimedeanAnalysis.evalTsum a.1 (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ' (c s))) h =
      (fun b : {a : Fin j → P // Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a} => fiberCombinationSupNorm S hj b.1 (fun s => Desingularization.NonarchimedeanAnalysis.evalTsum b.1 (c s)) h)
        ⟨evalTuple δ' a.1, evalTuple_mem_openUnitPolydisc hδa a.2⟩ := by
    intro a
    have e : (fun s => Desingularization.NonarchimedeanAnalysis.evalTsum a.1 (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ' (c s))) = fun s => Desingularization.NonarchimedeanAnalysis.evalTsum (evalTuple δ' a.1) (c s) :=
      funext fun s => evalAt_subst hδa a.2 (hc s)
    rw [e, hkey a.1 a.2]
  rw [iSup_congr hL]
  exact congrArg sSup (hsurj.range_comp (fun b : {a : Fin j → P // Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a} =>
    fiberCombinationSupNorm S hj b.1 (fun s => Desingularization.NonarchimedeanAnalysis.evalTsum b.1 (c s)) h))

end
end Desingularization.SemistableReduction.AnalyticFrames.CloseSubgroup

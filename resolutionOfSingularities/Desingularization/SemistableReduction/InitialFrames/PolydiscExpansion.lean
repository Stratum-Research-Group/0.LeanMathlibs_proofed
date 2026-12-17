import Desingularization.SemistableReduction.InitialFrames.AdjoinInitialCoords
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.ModelCoordinates
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : PowerSeriesModel p ι t j} {hj : j ≤ n}
  {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

lemma isBdd_mapCoeffsAlgHom_embedding (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) (h : Y.S.M) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs ((Desingularization.SemistableReduction.AffinoidFrames.TowerLayers.mapCoeffsAlgHom E'.i).comp Y.S.Φ h) := by
  refine ⟨‖L.η h‖, fun I => ?_⟩
  rw [AlgHom.comp_apply, Desingularization.SemistableReduction.AffinoidFrames.TowerLayers.mapCoeffsAlgHom_apply, coeff_map]
  show ‖E'.i (coeff I (Y.S.Φ h))‖ ≤ _
  rw [E'.iso]; exact Y.S.vc.contr h I

theorem exists_mem_polydisc_eq_expansion_of_initial_coords_eq [Fact p.Prime] [CharP k p] (Y : TaylorData L) (H : PolydiscHull L.η ⊤ (adjoinInitial k t j) (n - j))
    (Ψ : (⊤ : IntermediateField k K) →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q) (hOv : HasResiduePolydisc H Ψ)
    (hPo : IsUniversalPolydisc L.η ⊤ (adjoinInitial k t j) Ψ)
    (E' : BigIsometricExtension k E.Q) (Q Q' : K →ₐ[k] E'.Q) (x x' : Fin n → E'.Q) (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) (hx' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x')
    (hQ : ∀ h : Y.S.M, Q h = Desingularization.NonarchimedeanAnalysis.evalTsum x (map (E'.i : E.Q →+* E'.Q) (Y.S.Φ h)))
    (hQ' : ∀ h : Y.S.M, Q' h = Desingularization.NonarchimedeanAnalysis.evalTsum x' (map (E'.i : E.Q →+* E'.Q) (Y.S.Φ h)))
    (hb : ∀ m : Fin n, (m : ℕ) < j → x m = x' m)
    (g : E'.Q ≃ₐ[k] E'.Q) (hg : ∀ y, ‖g y‖ = ‖y‖) (hgQ : ∀ h, g (E'.i (L.η h)) = Q' h) :
    ∃ z : Fin (n - j) → E'.Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z ∧
      ∀ h : K, Q h = g (Desingularization.NonarchimedeanAnalysis.evalTsum z (map (E'.i : E.Q →+* E'.Q) (H.ex ⟨h, trivial⟩))) := by
  classical
  have : CompleteSpace E'.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E'.big.sph
  have : IsAlgClosed E'.Q := E'.big.ac
  have : CharP E'.Q p := charP_of_injective_algebraMap (algebraMap k E'.Q).injective p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  set i' : E.Q →ₐ[k] E'.Q := E'.i
  set Φs' : Y.S.M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E'.Q := (Desingularization.SemistableReduction.AffinoidFrames.TowerLayers.mapCoeffsAlgHom i').comp Y.S.Φ
  have hΦb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Φs' h) := isBdd_mapCoeffsAlgHom_embedding Y E'
  have hΦapp : ∀ h, Φs' h = map (i' : E.Q →+* E'.Q) (Y.S.Φ h) := fun h => rfl
  set Ψb := translatedExpansion Φs' hΦb j hx'
  set A := Y.S.a
  have hA := Y.S.pow_mem
  set ΨK := frobeniusRootExpansion (p := p) A hA Ψb
  set φ := (iterateFrobeniusEquiv E'.Q p A).symm
  set gs : E'.Q →ₐ[k] E'.Q := (g.symm : E'.Q ≃ₐ[k] E'.Q).toAlgHom
  set Ψ'' : (⊤ : IntermediateField k K) →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E'.Q :=
    ((Desingularization.SemistableReduction.AffinoidFrames.TowerLayers.mapCoeffsAlgHom gs).comp ΨK).comp (IntermediateField.topEquiv (F := k) (E := K)).toAlgHom
  have hΨ''app : ∀ h : K, Ψ'' ⟨h, trivial⟩ = map (gs : E'.Q →+* E'.Q) (ΨK h) := fun h => rfl
  have hbase_b : ∀ y : K, ∀ hy : y ∈ adjoinInitial k t j, Ψb ⟨y, adjoinInitial_le_model Y hy⟩ = C (Q' y) := by
    refine apply_eq_C_of_mem_adjoinInitial Y Ψb Q' fun a => ?_
    rw [translatedExpansion_apply, hΦapp]
    have hon : Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (map (i' : E.Q →+* E'.Q) (Y.S.Φ (baseElement Y a))) :=
      onlyIn_map _ _ (Y.S.base ⟨Fin.castLE hj a, a.2⟩)
    rw [comp_translateVertical_eq_C_of_onlyIn j x' hon]
    exact congrArg C (hQ' (baseElement Y a)).symm
  have hsg : ∀ y, g.symm (g y) = y := fun y => g.symm_apply_apply y
  have hgs_norm : ∀ y, ‖g.symm y‖ = ‖y‖ := fun y => by rw [← hg, g.apply_symm_apply]
  have hconstb : ∀ y : Y.S.M, constantCoeff (Ψb y) = Q' y := by
    intro y; rw [translatedExpansion_apply, constantCoeff_comp_translateVertical j hx' (hΦb y), hQ']; rfl
  have hconstK : ∀ h : K, constantCoeff (ΨK h) = Q' h := by
    intro h
    rw [frobeniusRootExpansion_apply, constantCoeff_map, hconstb]
    show φ (Q' (h ^ p ^ A)) = _
    rw [map_pow, iterateFrobeniusEquiv_symm_pow_eq_self]
  have hmax := hPo.max E' n Ψ''
    (fun h => by
      obtain ⟨h, -⟩ := h
      rw [hΨ''app, constantCoeff_map, hconstK, ← hgQ]
      exact hsg _)
    (fun h I => by
      obtain ⟨h, -⟩ := h
      rw [hΨ''app, coeff_map]
      show ‖g.symm (coeff I (ΨK h))‖ ≤ _
      rw [hgs_norm, frobeniusRootExpansion_apply, coeff_map]
      refine norm_iterateFrobeniusEquiv_symm_le A (norm_nonneg _) ?_
      rw [translatedExpansion_apply]
      refine (norm_coeff_comp_translateVertical_le j hx' (hΦb _) I).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (by positivity) fun J => ?_)
      rw [hΦapp, coeff_map]
      show ‖E'.i (coeff J (Y.S.Φ _))‖ ≤ _
      rw [E'.iso]
      refine (Y.S.vc.contr _ J).trans (le_of_eq ?_)
      show ‖L.η (h ^ p ^ A)‖ = _
      rw [map_pow, norm_pow])
    (fun h hh => by
      have e0 : h = ⟨h.1, trivial⟩ := rfl
      rw [e0, hΨ''app, frobeniusRootExpansion_apply]
      have hq : h.1 ^ p ^ A ∈ adjoinInitial k t j := pow_mem hh _
      have e : (⟨h.1 ^ p ^ A, hA h.1⟩ : Y.S.M) = ⟨h.1 ^ p ^ A, adjoinInitial_le_model Y hq⟩ := rfl
      rw [e, hbase_b _ hq, map_C, map_C, map_pow]
      show C (g.symm (φ (Q' h.1 ^ p ^ A))) = _
      rw [iterateFrobeniusEquiv_symm_pow_eq_self, ← hgQ, hsg])
  obtain ⟨τ, hτ, hτeq⟩ := hmax
  obtain ⟨c0, hc0, hc00, hc0eq⟩ := hOv
  set zz : Fin n → E'.Q := fun m => x m - x' m
  have hzz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc zz := fun m => by
    simp only [zz]
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hx m) (by rw [norm_neg]; exact hx' m))
  set w : Fin n → E'.Q := fun m => φ (zz m)
  have hw : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc w := fun m => norm_iterateFrobeniusEquiv_symm_lt_one A (hzz m)
  have hpt : (fun m : Fin n => x' m + if j ≤ (m : ℕ) then zz m else 0) = x := by
    funext m
    split_ifs with h
    · simp [zz]
    · rw [add_zero]; exact (hb m (by omega)).symm
  have hΨbB : ∀ y, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψb y) := by
    intro y
    obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hx'
    rw [translatedExpansion_apply]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp (admissible_translateVertical j hρ1.le hρ) hρ0 hρ1.le (hΦb y)
  have claim1 : ∀ h : K, Q h = Desingularization.NonarchimedeanAnalysis.evalTsum w (ΨK h) := by
    intro h
    rw [frobeniusRootExpansion_apply, evalAt_map_iterateFrobeniusEquiv_symm A hzz (hΨbB _), translatedExpansion_apply, evalAt_comp_translateVertical j hx' hzz (hΦb _), hpt]
    have e := hQ ⟨h ^ p ^ A, hA h⟩
    rw [← hΦapp] at e
    rw [← e]
    show Q h = φ (Q (h ^ p ^ A))
    rw [map_pow, iterateFrobeniusEquiv_symm_pow_eq_self]
  have claim2 : ∀ h : K, ΨK h = map (g : E'.Q →+* E'.Q) (Ψ'' ⟨h, trivial⟩) := by
    intro h
    rw [hΨ''app]
    ext I
    rw [coeff_map, coeff_map]
    exact (g.apply_symm_apply _).symm
  have hexB : ∀ h : K, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (i' : E.Q →+* E'.Q) (H.ex ⟨h, trivial⟩)) := by
    intro h
    refine ⟨‖L.η h‖, fun I => ?_⟩
    rw [coeff_map]
    show ‖E'.i _‖ ≤ _
    rw [E'.iso]
    by_cases hI : I = 0
    · subst hI; rw [coeff_zero_eq_constantCoeff_apply, H.const]
    by_cases hh : h = 0
    · subst hh
      have : (⟨0, trivial⟩ : (⊤ : IntermediateField k K)) = 0 := rfl
      rw [this, map_zero, map_zero, norm_zero]; exact norm_nonneg _
    · exact (H.cls ⟨h, trivial⟩ (fun e => hh (congrArg Subtype.val e)) I hI).le
  have hΨB : ∀ h : K, ∀ I, ‖coeff I (map (i' : E.Q →+* E'.Q) (Ψ ⟨h, trivial⟩))‖ ≤ ‖L.η h‖ := by
    intro h I
    rw [coeff_map]
    show ‖E'.i _‖ ≤ _
    rw [E'.iso]; exact hPo.contr _ I
  have hsubB : ∀ h : K, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst τ (map (i' : E.Q →+* E'.Q) (Ψ ⟨h, trivial⟩))) := fun h =>
    ⟨‖L.η h‖, Desingularization.SemistableReduction.AffinoidFrames.RestrictedSeries.norm_coeff_subst_le (fun l => (hτ l).1) (fun l => (hτ l).2) (hΨB h)⟩
  set u : Fin n → E'.Q := fun m => g.symm (w m)
  have hu : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc u := fun m => by simp only [u]; rw [hgs_norm]; exact hw m
  set v : Fin (n - j) → E'.Q := fun l => Desingularization.NonarchimedeanAnalysis.evalTsum u (τ l)
  have hv : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc v := fun l => norm_evalAt_lt_one_of_norm_coeff_le_one (hτ l).1 (hτ l).2 hu
  have hc0i : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (map (i' : E.Q →+* E'.Q) (c0 l)) ∧ constantCoeff (map (i' : E.Q →+* E'.Q) (c0 l)) = 0 := by
    intro l
    refine ⟨fun I => ?_, by rw [constantCoeff_map, hc00, map_zero]⟩
    rw [coeff_map]; show ‖E'.i _‖ ≤ 1; rw [E'.iso]; exact (hc0.1 l).1 I
  set z : Fin (n - j) → E'.Q := fun l => Desingularization.NonarchimedeanAnalysis.evalTsum v (map (i' : E.Q →+* E'.Q) (c0 l))
  have hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z := fun l => norm_evalAt_lt_one_of_norm_coeff_le_one (hc0i l).1 (hc0i l).2 hv
  refine ⟨z, hz, fun h => ?_⟩
  rw [claim1, claim2, hτeq]
  have e1 := Desingularization.SemistableReduction.ArtinSchreierDiscs.BaseChangeJacobian.evalAt_map_equiv g.toRingEquiv hg hw (hsubB h)
  erw [e1]
  show g (Desingularization.NonarchimedeanAnalysis.evalTsum u (subst τ _)) = _
  refine congrArg g ?_
  rw [Desingularization.SemistableReduction.AnalyticFrames.TotalDegreeTruncation.evalAt_subst (fun l => (hτ l).2) (fun l => (hτ l).1) hu (⟨_, hΨB h⟩)]
  rw [← hc0eq, map_subst (hasSubst_of_constantCoeff_zero hc00)]
  rw [Desingularization.SemistableReduction.AffinoidFrames.FiberNorms.evalAt_subst hc0i (hexB h) hv]

end Desingularization.SemistableReduction.AffinoidFrames.ModelCoordinates

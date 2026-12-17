import Desingularization.SemistableReduction.PthRootSeries.LiftToIntegers
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ArtinSchreierLeafTower
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.ArtinSchreierDiscs.PowerVariableSubstitution

section
variable {R : Type u} [NormedField R] {j : ℕ}

lemma constantCoeff_artinSchreierSubst {p : ℕ} (hp : 0 < p) (a : Fin j) (π : R) (m : Fin j) :
    constantCoeff (artinSchreierSubst p a π m : MvPowerSeries (Fin j) R) = 0 := by
  unfold artinSchreierSubst; split_ifs <;> simp [hp.ne']

lemma map_artinSchreierSubst {S : Type u} [NormedField S] (h : R →+* S) (p : ℕ) (a : Fin j) (π : R) (m : Fin j) :
    map h (artinSchreierSubst p a π m : MvPowerSeries (Fin j) R) = artinSchreierSubst p a (h π) m := by
  unfold artinSchreierSubst; split_ifs <;> simp

lemma subst_artinSchreierSubst {p : ℕ} {σ : Type} {x : Fin j → MvPowerSeries σ R} (hx : ∀ m, constantCoeff (x m) = 0)
    (a : Fin j) (π : R) (m : Fin j) :
    subst x (artinSchreierSubst p a π m : MvPowerSeries (Fin j) R) = if m = a then x a ^ p - C (π ^ (p - 1)) * x a else x m := by
  unfold artinSchreierSubst
  split_ifs with h
  · subst h
    rw [subst_sub (hasSubst_of_constantCoeff_eq_zero hx), subst_pow (hasSubst_of_constantCoeff_eq_zero hx), subst_mul (hasSubst_of_constantCoeff_eq_zero hx), subst_X hx, subst_C]
  · exact subst_X hx m

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma coeffsNormLeOne_artinSchreierSubst {p : ℕ} (a : Fin j) {π : P} (hπ : ‖π‖ ≤ 1) (m : Fin j) : CoeffsNormLeOne (artinSchreierSubst p a π m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  unfold artinSchreierSubst
  split_ifs
  · exact coeffsNormLeOne_sub (coeffsNormLeOne_pow (coeffsNormLeOne_X _) _)
      (coeffsNormLeOne_mul (coeffsNormLeOne_C (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hπ)) (coeffsNormLeOne_X _))
  · exact coeffsNormLeOne_X _

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma powerSeries_subst_map_subst {Q : Type u} [CommRing Q] (i : P →+* Q) {σ : Type} [Finite σ] {e g : PowerSeries P}
    {θ : MvPowerSeries σ Q} (he0 : PowerSeries.constantCoeff e = 0) (hθ0 : constantCoeff θ = 0) :
    PowerSeries.subst θ (PowerSeries.map i (PowerSeries.subst e g)) =
      PowerSeries.subst (PowerSeries.subst θ (PowerSeries.map i e)) (PowerSeries.map i g) := by
  show subst (fun _ : Unit => θ) (map i (subst (fun _ : Unit => e) g)) =
    subst (fun _ : Unit => subst (fun _ : Unit => θ) (map i e)) (map i g)
  rw [map_subst (fun _ => he0) i, subst_subst (fun _ => constantCoeff_map_eq_zero i he0) (fun _ => hθ0)]

noncomputable def artinSchreierLevelMap (p : ℕ) (v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (a : Fin j) (π : P) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  fun n => subst (artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v n)

lemma constantCoeff_artinSchreierLevelMap {p : ℕ} (hp : 0 < p) {v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hv0 : ∀ m, constantCoeff (v m) = 0) (a : Fin j)
    (π : P) (n : Fin j) : constantCoeff (artinSchreierLevelMap p v a π n) = 0 :=
  constantCoeff_subst_eq_zero (constantCoeff_artinSchreierSubst hp a π) (hv0 n)

lemma coeffsNormLeOne_artinSchreierLevelMap {p : ℕ} (hp : 0 < p) {v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hvI : ∀ m, CoeffsNormLeOne (v m)) (a : Fin j)
    {π : P} (hπ : ‖π‖ ≤ 1) (n : Fin j) : CoeffsNormLeOne (artinSchreierLevelMap p v a π n) :=
  coeffsNormLeOne_subst (constantCoeff_artinSchreierSubst hp a π) (coeffsNormLeOne_artinSchreierSubst a hπ) (hvI n)

lemma subst_artinSchreierLevelMap_eq_artinSchreierSubst {p : ℕ} (hp : 0 < p) {v d : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hv0 : ∀ m, constantCoeff (v m) = 0)
    (hd0 : ∀ m, constantCoeff (d m) = 0) (hvd : ∀ m, subst v (d m) = X m) (a : Fin j) (π : P) (n : Fin j) :
    subst (artinSchreierLevelMap p v a π) (d n) = artinSchreierSubst p a π n := by
  unfold artinSchreierLevelMap
  rw [← subst_subst hv0 (constantCoeff_artinSchreierSubst hp a π), hvd n, subst_X (constantCoeff_artinSchreierSubst hp a π)]

theorem isLeafDisc_subst_artinSchreierLevelMap {p : ℕ} (hp : 0 < p) (F' v d : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (a : Fin j) {π : P} (hπ : ‖π‖ ≤ 1)
    (U u' : Fin j → PowerSeries P) (A' e y : PowerSeries P)
    (hv0 : ∀ m, constantCoeff (v m) = 0) (hvI : ∀ m, CoeffsNormLeOne (v m))
    (hd0 : ∀ m, constantCoeff (d m) = 0) (hdI : ∀ m, CoeffsNormLeOne (d m))
    (hdv : ∀ m, subst d (v m) = X m) (hvd : ∀ m, subst v (d m) = X m)
    (hL : IsLeafDisc F' U u' A') (hE : IsUniversalArtinSchreierSolution p π (subst u' (d a)) e y)
    (hy0 : PowerSeries.constantCoeff y = 0) :
    IsLeafDisc (fun m => subst (artinSchreierLevelMap p v a π) (F' m)) U
      (fun m => if m = a then y else PowerSeries.subst e (subst u' (d m))) (PowerSeries.subst e A') := by
  obtain ⟨hu', hA'I, hA'0, hA'u, hA'1, hA'eq, hA'univ⟩ := hL
  obtain ⟨he0, heI, heu, he1, hyI, hyeq, hEuniv⟩ := hE
  set ut : Fin j → PowerSeries P := fun n => subst u' (d n) with hut
  set u : Fin j → PowerSeries P := fun m => if m = a then y else PowerSeries.subst e (ut m) with hu
  have hu'0 : ∀ m, constantCoeff (u' m) = 0 := fun m => (hu' m).2
  have hu'I : ∀ m, CoeffsNormLeOne (u' m) := fun m => (hu' m).1
  have hut0 : ∀ m, constantCoeff (ut m) = 0 := fun m => constantCoeff_subst_eq_zero hu'0 (hd0 m)
  have hutI : ∀ m, CoeffsNormLeOne (ut m) := fun m => coeffsNormLeOne_subst hu'0 hu'I (hdI m)
  have he0' : ∀ _ : Unit, constantCoeff e = 0 := fun _ => he0
  have hu0 : ∀ m, constantCoeff (u m) = 0 := fun m => by
    simp only [hu]; split_ifs
    · exact hy0
    · exact constantCoeff_subst_eq_zero he0' (hut0 m)
  have huI : ∀ m, CoeffsNormLeOne (u m) := fun m => by
    simp only [hu]; split_ifs
    · exact hyI
    · exact coeffsNormLeOne_subst he0' (fun _ => heI) (hutI m)
  have hg0 := constantCoeff_artinSchreierLevelMap hp hv0 a π
  have K1 : ∀ n, subst u (artinSchreierSubst p a π n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst (fun _ : Unit => e) (ut n) := fun n => by
    rw [subst_artinSchreierSubst hu0]
    split_ifs with h
    · subst h; simp only [hu, if_pos rfl]; exact hyeq
    · simp only [hu, if_neg h]; rfl
  have K2 : ∀ m, subst u (artinSchreierLevelMap p v a π m) = subst (fun _ : Unit => e) (u' m) := fun m => by
    unfold artinSchreierLevelMap
    rw [subst_subst (constantCoeff_artinSchreierSubst hp a π) hu0, funext K1, ← subst_subst hut0 he0', hut, ← subst_subst hd0 hu'0, hdv m, subst_X hu'0]
  have K3 : ∀ m, subst u (subst (artinSchreierLevelMap p v a π) (F' m)) =
      PowerSeries.subst (PowerSeries.subst e A') (U m) := fun m => by
    rw [subst_subst hg0 hu0, funext K2, ← subst_subst hu'0 he0', hA'eq m]
    exact subst_subst (fun _ => hA'0) he0' (U m)
  refine ⟨fun m => ⟨huI m, hu0 m⟩, coeffsNormLeOne_subst he0' (fun _ => heI) hA'I, constantCoeff_subst_eq_zero he0' hA'0,
    exists_norm_coeff_subst_eq_one heI he0 heu hA'I hA'u, by rw [powerSeries_coeff_one_subst he0]; exact mul_ne_zero hA'1 he1, K3, ?_⟩
  intro Q _ _ i hi σ _ x f hx hf hf0 hxf
  have hx0 : ∀ m, constantCoeff (x m) = 0 := fun m => (hx m).2
  have hgm0 : ∀ n, constantCoeff (map i (artinSchreierLevelMap p v a π n)) = 0 := fun n => constantCoeff_map_eq_zero i (hg0 n)
  set x' : Fin j → MvPowerSeries σ Q := fun n => subst x (map i (artinSchreierLevelMap p v a π n)) with hx'
  have hx'0 : ∀ n, constantCoeff (x' n) = 0 := fun n => constantCoeff_subst_eq_zero hx0 (hgm0 n)
  have hx'I : ∀ n, CoeffsNormLeOne (x' n) := fun n =>
    coeffsNormLeOne_subst hx0 (fun m => (hx m).1) (coeffsNormLeOne_map hi (coeffsNormLeOne_artinSchreierLevelMap hp hvI a hπ n))
  have hx'eq : ∀ m, subst x' (map i (F' m)) = PowerSeries.subst f (PowerSeries.map i (U m)) := fun m => by
    rw [← hxf m, map_subst hg0 i, subst_subst hgm0 hx0]
  obtain ⟨θ₁, hθ₁I, hθ₁0, hθ₁f, hθ₁x⟩ :=
    hA'univ Q i hi σ x' f (fun m => ⟨hx'I m, hx'0 m⟩) hf hf0 hx'eq
  have K4 : ∀ n, subst x (map i (artinSchreierSubst p a π n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) =
      subst (fun _ : Unit => θ₁) (map i (ut n)) := fun n => by
    rw [← subst_artinSchreierLevelMap_eq_artinSchreierSubst hp hv0 hd0 hvd a π n, map_subst hg0 i, subst_subst hgm0 hx0]
    change subst x' _ = _
    rw [show x' = fun s => subst (fun _ : Unit => θ₁) (map i (u' s)) from funext hθ₁x]
    rw [← subst_subst (fun s => constantCoeff_map_eq_zero i (hu'0 s)) (fun _ => hθ₁0), ← map_subst hu'0 i]
  have hxa : x a ^ p - C (i π ^ (p - 1)) * x a =
      PowerSeries.subst θ₁ (PowerSeries.map i (subst u' (d a))) := by
    have := K4 a
    rw [map_artinSchreierSubst, subst_artinSchreierSubst hx0, if_pos rfl] at this
    exact this
  obtain ⟨θ, hθI, hθ0, hθe, hθy⟩ := hEuniv Q i hi σ (x a) θ₁ (hx a).1
    (by rw [hy0, map_zero]; exact hx0 a) hθ₁I hθ₁0 hxa
  refine ⟨θ, hθI, hθ0, ?_, fun m => ?_⟩
  · rw [← hθ₁f, ← hθe, powerSeries_subst_map_subst i he0 hθ0]
  · by_cases h : m = a
    · subst h; simp only [hu, if_pos rfl]; exact hθy.symm
    · simp only [hu, if_neg h]
      have := K4 m
      rw [map_artinSchreierSubst, subst_artinSchreierSubst hx0, if_neg h] at this
      rw [this, powerSeries_subst_map_subst i he0 hθ0, hθe]; rfl

end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.ArtinSchreierLeafTower

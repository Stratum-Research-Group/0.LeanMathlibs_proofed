import Desingularization.SemistableReduction.InitialFrames.TaylorEvalHom
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.BasisSpanApproximation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n}
  {κ : DiscQuotientKind} [CharP k p] [Fact p.Prime] {Y : LevelData p η t j hj κ}

lemma exists_algEquiv_eq_of_norm_sub_le (E : BigIsometricExtension k P) (ψ : Y.KKj →+* E.Q) {ρ : ℝ} (hρ1 : ρ < 1)
    (hψ : ∀ y, ‖ψ y - E.i y‖ ≤ ρ * ‖y‖)
    (hk : ∀ (c : k) (hc : algebraMap k P c ∈ Y.KKj), ψ ⟨_, hc⟩ = algebraMap k E.Q c) :
    ∃ g : E.Q ≃ₐ[k] E.Q, Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧ ∀ y : Y.KKj, g (E.i y) = ψ y := by
  have := E.big.ac
  let L : Subfield E.Q := Y.KKj.map (E.i : P →+* E.Q)
  have inj : ∀ y y' : Y.KKj, E.i y = E.i y' → y = y' := fun y y' h =>
    Subtype.ext ((E.i : P →+* E.Q).injective h)
  have hpre : ∀ x : L, ∃ y : Y.KKj, E.i y = x := fun x => by
    obtain ⟨y, hy, e⟩ := Subfield.mem_map.1 x.2
    exact ⟨⟨y, hy⟩, e⟩
  choose pre hpre using hpre
  have pre_i : ∀ (y : Y.KKj) (h : E.i y ∈ L), pre ⟨E.i y, h⟩ = y := fun y h => inj _ _ (hpre _)
  let s : L →+* E.Q :=
    { toFun := fun x => ψ (pre x)
      map_one' := by rw [inj (pre 1) 1 (by rw [hpre]; simp), map_one]
      map_mul' := fun x y => by
        rw [inj (pre (x * y)) (pre x * pre y) (by rw [hpre]; simp [hpre]), map_mul]
      map_zero' := by rw [inj (pre 0) 0 (by rw [hpre]; simp), map_zero]
      map_add' := fun x y => by
        rw [inj (pre (x + y)) (pre x + pre y) (by rw [hpre]; simp [hpre]), map_add] }
  have hs : ∀ x : L, x ≠ 0 → ‖s x - x‖ < ‖(x : E.Q)‖ := by
    intro x hx
    have hy : pre x ≠ 0 := by
      intro h
      apply hx
      apply Subtype.ext
      rw [← hpre x, h]
      simp
    show ‖ψ (pre x) - x‖ < _
    rw [← hpre x, E.iso]
    have : 0 < ‖pre x‖ := norm_pos_iff.2 hy
    have h3 : ρ * ‖pre x‖ < ‖pre x‖ := by nlinarith
    exact (hψ (pre x)).trans_lt h3
  obtain ⟨r, hr, hext⟩ := Desingularization.AbsorbingWords.smallEmbeddingExtendsToRingEquiv E.Q E.big.sph L s hs
  have hri : ∀ y : Y.KKj, r (E.i y) = ψ y := fun y => by
    have h := hext ⟨E.i y, Subfield.mem_map.2 ⟨y, y.2, rfl⟩⟩
    rw [h]
    show ψ (pre _) = _
    rw [pre_i]
  have hkm : ∀ c : k, algebraMap k P c ∈ Y.KKj := fun c => by
    have h1 : algebraMap k P c ∈ Y.T.K' := Y.T.le₁ (Y.T.P₀_k c)
    have h2 : algebraMap k P c ∈ Y.Kj := by
      rw [Y.Kj_eq]
      exact (le_sup_left : Y.T.K' ≤ _) h1
    exact Y.Kj_le h2
  have hf : ∀ c : k, r (algebraMap k E.Q c) = algebraMap k E.Q c := fun c => by
    have h := hri ⟨_, hkm c⟩
    rw [hk c (hkm c)] at h
    calc r (algebraMap k E.Q c) = r (E.i (algebraMap k P c)) := by rw [E.i.commutes]
      _ = _ := h
  exact ⟨AlgEquiv.ofRingEquiv (f := r) hf, fun a ha => hr a ha, fun y => hri y⟩

section
variable (D : QuotientTowerData Y) (E : BigIsometricExtension k P) [CompleteSpace E.Q] (σ : E.Q ≃ₐ[k] E.Q)

omit [CharP k p] in
lemma norm_levelCoord_le_one (m : Fin j) : ‖(Y.uj m : P)‖ ≤ 1 :=
  (Y.opbj.2 0 (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)).2 m

noncomputable def levelCoordDisplacement (m : Fin j) : E.Q := σ (E.i (Y.uj m)) - E.i (Y.uj m)

variable (hσ : IsIsometryFixing (E.i '' Y.T.K') σ)
include D hσ

lemma norm_levelCoordDisplacement_le_uniformConstant (m : Fin j) : ‖levelCoordDisplacement (Y := Y) E σ m‖ ≤ uniformConstant D :=
  (norm_sub_le_uniformConstant_mul_of_mem_levelField D E σ hσ (Y.uj m).2).trans (mul_le_of_le_one_right (uniformConstant_nonneg D) (norm_levelCoord_le_one m))

lemma norm_levelCoordDisplacement_lt_one (m : Fin j) : ‖levelCoordDisplacement (Y := Y) E σ m‖ < 1 := (norm_levelCoordDisplacement_le_uniformConstant D E σ hσ m).trans_lt (uniformConstant_lt_one D)

lemma taylorEvalHom_eq_of_mem_levelField (hUU : UniversalPolydiscs.TaylorMapUniquenessDisplacement.{u} p) {x : P} (hx : x ∈ Y.Kj) :
    taylorEvalHom Y E (norm_levelCoordDisplacement_lt_one D E σ hσ) ⟨x, Y.Kj_le hx⟩ = σ (E.i x) := by
  have := charP_of_algebra (k := k) (p := p) P
  have := charP_subfield (p := p) Y.Kj
  set ψ := taylorEvalHom Y E (norm_levelCoordDisplacement_lt_one D E σ hσ)
  let φ : Y.Kj →+* E.Q := ((σ : E.Q →+* E.Q).comp (E.i : P →+* E.Q)).comp Y.Kj.subtype
  let φ' : Y.Kj →+* E.Q := ψ.comp (Subfield.inclusion Y.Kj_le)
  have hφ : ∀ y, ‖φ y‖ ≤ ‖y‖ := fun y => by
    show ‖σ (E.i y)‖ ≤ ‖(y : P)‖
    rw [hσ.1, E.iso]
  have hclose : ∀ y, ‖φ' y - φ y‖ ≤ uniformConstant D * ‖y‖ := fun y => by
    have h1 := norm_taylorEvalHom_sub_le Y E (norm_levelCoordDisplacement_lt_one D E σ hσ) (uniformConstant_nonneg D) (uniformConstant_lt_one D) (norm_levelCoordDisplacement_le_uniformConstant D E σ hσ)
      (Subfield.inclusion Y.Kj_le y)
    have h2 := norm_sub_le_uniformConstant_mul_of_mem_levelField D E σ hσ y.2
    have e : φ' y - φ y = (ψ (Subfield.inclusion Y.Kj_le y) - E.i y) + -(σ (E.i y) - E.i y) := by
      show ψ _ - σ (E.i y) = _
      ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 (by rw [norm_neg]; exact h2))
  have hagree : ∀ m, φ' (Y.uj m) = φ (Y.uj m) := fun m => by
    show ψ ⟨(Y.uj m : P), _⟩ = σ (E.i (Y.uj m))
    have e : (⟨(Y.uj m : P), Y.Kj_le (Y.uj m).2⟩ : Y.KKj) = Y.εj (Fin.castLE hj m) :=
      Subtype.ext (levelCoord_eq_completedCoord_castLE Y m)
    rw [e, taylorEvalHom_completedCoord, extendByZero_castLE, ← levelCoord_eq_completedCoord_castLE, levelCoordDisplacement]
    ring
  have key := (hUU Y.Kj (Fin j) Y.uj Y.opbj E.Q φ hφ).1 φ' (uniformConstant D) (uniformConstant_lt_one D) hclose hagree
  exact congrArg (fun f : Y.Kj →+* E.Q => f ⟨x, hx⟩) key
end

end
end Desingularization.SemistableReduction.AffinoidFrames.BasisSpanApproximation

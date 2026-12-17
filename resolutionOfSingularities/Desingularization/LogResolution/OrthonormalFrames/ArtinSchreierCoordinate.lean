import Desingularization.LogResolution.OrthonormalFrames.ArtinSchreierProduct
open scoped NNReal
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.DeckTransformations.ArtinSchreierCoordinates

variable {k : Type u} [Field k] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]
  [CompleteSpace P]

def IsTranslationInvariant (a : Fin j) (π : P) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Prop :=
  ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → Desingularization.NonarchimedeanAnalysis.evalTsum (Function.update x a (x a + π)) g = Desingularization.NonarchimedeanAnalysis.evalTsum x g

noncomputable def artinSchreierCoord (p : ℕ) (a : Fin j) (π : P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ p - C (π ^ (p - 1)) * X a

lemma hasBoundedCoeffs_artinSchreierCoord (p : ℕ) (a : Fin j) (π : P) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (artinSchreierCoord p a π) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a) p) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a))

lemma evalTsum_artinSchreierCoord (p : ℕ) (a : Fin j) (π : P) {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) :
    Desingularization.NonarchimedeanAnalysis.evalTsum x (artinSchreierCoord p a π) = x a ^ p - π ^ (p - 1) * x a := by
  rw [artinSchreierCoord, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hx (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a) p) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a)),
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_pow hx (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hx (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]

lemma norm_natCast_mul_lt_one {π : P} (hπ : ‖π‖ < 1) (n : ℕ) : ‖(n : P) * π‖ < 1 := by
  rw [norm_mul]
  calc ‖(n : P)‖ * ‖π‖ ≤ 1 * ‖π‖ :=
        mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_natCast_le_one P n) (norm_nonneg _)
    _ < 1 := by rw [one_mul]; exact hπ

lemma inOpenUnitPolydisc_update_add {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) (a : Fin j) {π : P} (hπ : ‖π‖ < 1) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (Function.update x a (x a + π)) :=
  inOpenUnitPolydisc_update hx a (lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (hx a) hπ))

lemma evalTsum_update_natCast_mul_of_isTranslationInvariant {a : Fin j} {π : P} (hπ : ‖π‖ < 1) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : IsTranslationInvariant a π g) {x : Fin j → P}
    (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) (n : ℕ) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (Function.update x a ((n : P) * π)) g = Desingularization.NonarchimedeanAnalysis.evalTsum (Function.update x a 0) g := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hy := inOpenUnitPolydisc_update hx a (norm_natCast_mul_lt_one hπ n)
    have e := hg _ hy
    rw [Function.update_idem, Function.update_self] at e
    rw [← ih, ← e]
    congr 2
    push_cast; ring

lemma evalTsum_artinSchreierCoord_update_add (p : ℕ) [hp : Fact p.Prime] [CharP P p] (a : Fin j) {π : P} (hπ : ‖π‖ < 1) {x : Fin j → P}
    (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) : Desingularization.NonarchimedeanAnalysis.evalTsum (Function.update x a (x a + π)) (artinSchreierCoord p a π) = Desingularization.NonarchimedeanAnalysis.evalTsum x (artinSchreierCoord p a π) := by
  rw [evalTsum_artinSchreierCoord p a π (inOpenUnitPolydisc_update_add hx a hπ), evalTsum_artinSchreierCoord p a π hx, Function.update_self, add_pow_char,
    mul_add, pow_sub_one_mul hp.out.ne_zero]
  ring

lemma artinSchreierCoord_ne_zero (p : ℕ) [hp : Fact p.Prime] (a : Fin j) {π : P} (hπ : π ≠ 0) : artinSchreierCoord p a π ≠ 0 := by
  intro h
  have h1 := congrArg (coeff (Finsupp.single a 1)) h
  have hne : Finsupp.single a p ≠ Finsupp.single a 1 := by
    intro e
    have := congrArg (fun I => I a) e
    simp only [Finsupp.single_eq_same] at this
    exact hp.out.one_lt.ne' this
  rw [artinSchreierCoord, map_sub, X_pow_eq, coeff_monomial, if_neg hne.symm, coeff_C_mul, coeff_X, if_pos rfl,
    map_zero] at h1
  simp only [zero_sub, mul_one, neg_eq_zero] at h1
  exact pow_ne_zero _ hπ h1

lemma norm_castHom_le_one (p : ℕ) [Fact p.Prime] [CharP P p] (c : ZMod p) :
    ‖ZMod.castHom (dvd_refl p) P c‖ ≤ 1 := by
  rw [ZMod.castHom_apply, ← ZMod.natCast_val]
  exact IsUltrametricDist.norm_natCast_le_one P _

theorem exists_eq_specializeCoord_add_artinSchreierCoord_mul (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (p : ℕ) [hp : Fact p.Prime] [CharP P p] (a : Fin j) {π : P} (hπ0 : π ≠ 0)
    (hπ : ‖π‖ < 1) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (hinv : IsTranslationInvariant a π g) :
    ∃ q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs q ∧ Desingularization.NonarchimedeanAnalysis.supNorm q ≤ Desingularization.NonarchimedeanAnalysis.supNorm g ∧ IsTranslationInvariant a π q ∧ g = specializeCoord a 0 g + artinSchreierCoord p a π * q := by
  classical
  set ψ := ZMod.castHom (dvd_refl p) P
  have h0 : ‖(0 : P)‖ < 1 := by simp
  set g' := g - specializeCoord a 0 g with hg'
  have hR := hasBoundedCoeffs_specializeCoord hg a h0.le
  have hgb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hg hR
  have hbn : ∀ c : ZMod p, ‖ψ c * π‖ < 1 := fun c => by
    rw [norm_mul]
    calc ‖ψ c‖ * ‖π‖ ≤ 1 * ‖π‖ := mul_le_mul_of_nonneg_right (norm_castHom_le_one p c) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hπ
  have hinj : Function.Injective fun c : ZMod p => ψ c * π := fun c c' h =>
    ψ.injective (mul_right_cancel₀ hπ0 h)
  obtain ⟨q, hq, hqs, hqe⟩ := exists_eq_prod_X_sub_C_mul_of_evalTsum_eq_zero hP a (Finset.univ.image fun c : ZMod p => ψ c * π)
    (fun b hb => by obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hb; exact hbn c) g' hgb
    (fun b hb x hx => by
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hb
      have hy := inOpenUnitPolydisc_update hx a (hbn c)
      rw [hg', Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hy hg hR, evalTsum_specializeCoord hg a h0 hy, Function.update_idem]
      have : ψ c = ((c.val : ℕ) : P) := by rw [ZMod.castHom_apply, ZMod.natCast_val]
      rw [this, evalTsum_update_natCast_mul_of_isTranslationInvariant hπ hinv hx, sub_self])
  rw [Finset.prod_image (fun c _ c' _ h => hinj h), prod_X_sub_C_eq_artinSchreier p a π hπ0] at hqe
  change g' = artinSchreierCoord p a π * q at hqe
  refine ⟨q, hq, hqs.trans ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_sub_le hg hR).trans (max_le le_rfl (supNorm_specializeCoord_le hg a h0.le))), ?_, ?_⟩
  · set e : Fin j → P := Function.update 0 a π
    have he : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e := inOpenUnitPolydisc_update (fun m => by simp) a hπ
    have hT : ∀ x : Fin j → P, (fun m => e m + x m) = Function.update x a (x a + π) := by
      intro x; funext m
      rcases eq_or_ne m a with rfl | h
      · simp [e, add_comm]
      · simp [e, Function.update_of_ne h]
    set Δ := Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst e) q - q
    have hΔb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs Δ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp_translateSubst he hq) hq
    have hev : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → Desingularization.NonarchimedeanAnalysis.evalTsum x Δ = Desingularization.NonarchimedeanAnalysis.evalTsum (Function.update x a (x a + π)) q - Desingularization.NonarchimedeanAnalysis.evalTsum x q := by
      intro x hx
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hx (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp_translateSubst he hq) hq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp_translateSubst he hx hq, hT]
    have hg'T : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → Desingularization.NonarchimedeanAnalysis.evalTsum (Function.update x a (x a + π)) g' = Desingularization.NonarchimedeanAnalysis.evalTsum x g' := by
      intro x hx
      have hTx := inOpenUnitPolydisc_update_add hx a hπ
      rw [hg', Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hTx hg hR, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hx hg hR, hinv x hx]
      congr 1
      exact evalTsum_eq_of_free (free_specializeCoord a 0 g) (fun m hm => by rw [Function.update_of_ne hm])
    have hz : artinSchreierCoord p a π * Δ = 0 := by
      refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_forall_evalTsum_eq_zero_of_isLargeValuedField hP (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_artinSchreierCoord p a π) hΔb) (fun x hx => ?_)
      have hTx := inOpenUnitPolydisc_update_add hx a hπ
      have e1 := hg'T x hx
      rw [hqe, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hTx (hasBoundedCoeffs_artinSchreierCoord p a π) hq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hx (hasBoundedCoeffs_artinSchreierCoord p a π) hq,
        evalTsum_artinSchreierCoord_update_add p a hπ hx] at e1
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hx (hasBoundedCoeffs_artinSchreierCoord p a π) hΔb, hev x hx, mul_sub, e1, sub_self]
    have hΔ : Δ = 0 := (mul_eq_zero.1 hz).resolve_left (artinSchreierCoord_ne_zero p a hπ0)
    intro x hx
    have := hev x hx
    rw [hΔ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero] at this
    exact (sub_eq_zero.1 this.symm)
  · rw [← hqe, hg']; ring

end Desingularization.LogResolution.DeckTransformations.ArtinSchreierCoordinates

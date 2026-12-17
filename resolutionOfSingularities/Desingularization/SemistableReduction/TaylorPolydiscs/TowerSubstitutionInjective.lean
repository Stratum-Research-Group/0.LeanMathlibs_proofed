import Desingularization.SemistableReduction.TaylorPolydiscs.OpenPolydiscFiberCount
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.ArtinSchreierFibers

variable {j : ℕ}

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma subst_injective_of_leftInverse {W G : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hW : HasSubst W) (hG : HasSubst G)
    (h : ∀ m, subst G (W m) = X m) : Function.Injective (subst (R := E) W : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) := by
  intro f g hfg
  have := congrArg (subst G) hfg
  rwa [subst_comp_subst_apply hW hG, subst_comp_subst_apply hW hG,
    show (fun m => subst G (W m)) = (X : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) from funext h, subst_self] at this

lemma exists_subst_artinSchreierSubst_eq_X {p : ℕ} (hp : 2 ≤ p) (a : Fin j) {π : E} (hπ : π ≠ 0) (hπ1 : ‖π‖ ≤ 1) :
    ∃ G : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E, (∀ m, constantCoeff (G m) = 0) ∧ ∀ m, subst G (artinSchreierSubst p a π m) = X m := by
  classical
  set d : Fin j → E := fun m => if m = a then -(π ^ (p - 1)) else 1 with hd
  have hd0 : ∀ m, d m ≠ 0 := by
    intro m; simp only [hd]; split_ifs
    · exact neg_ne_zero.2 (pow_ne_zero _ hπ)
    · exact one_ne_zero
  have hE1 : ∀ m l, coeff (Finsupp.single l 1) (artinSchreierSubst p a π m) = Matrix.diagonal d m l := by
    intro m l
    rw [Matrix.diagonal_apply]
    rcases eq_or_ne m a with rfl | hm
    · rw [artinSchreierSubst_self, map_sub, coeff_X_pow, coeff_C_mul, coeff_X]
      have h1 : (Finsupp.single l 1 = Finsupp.single m p) = False := by
        rw [eq_iff_iff, iff_false, Finsupp.single_eq_single_iff]; omega
      by_cases hl : m = l
      · subst hl; simp [hd, h1]
      · simp [hd, h1, hl, Ne.symm hl, Finsupp.single_left_inj]
    · rw [artinSchreierSubst_of_ne p π hm, coeff_X]
      by_cases hl : m = l
      · subst hl; simp [hd, hm]
      · simp [hl, Ne.symm hl, Finsupp.single_left_inj]
  have hAB : Matrix.diagonal d * Matrix.diagonal d⁻¹ = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext m; rw [Pi.inv_apply, mul_inv_cancel₀ (hd0 m)]
  obtain ⟨G, hG0, -, hG⟩ := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.exists_subst_inverse_of_mul_eq_one (artinSchreierSubst p a π) (Matrix.diagonal d)
    (Matrix.diagonal d⁻¹) (fun m => (integralWithZeroConstantCoeff_artinSchreierSubst (by omega) a hπ1 m).2) hE1 hAB
  exact ⟨G, hG0, hG⟩

variable [CompleteSpace E]

theorem subst_injective_of_isArtinSchreierTower {p : ℕ} (hp : 2 ≤ p) {r : ℕ} {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (h : IsArtinSchreierTower p r W) :
    Function.Injective (subst (R := E) W : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) := by
  induction h with
  | base v hv =>
    obtain ⟨v', hv'A, _, h2⟩ := exists_inverse_of_isAutFixingOrigin hv
    exact subst_injective_of_leftInverse (integralWithZeroConstantCoeff_of_isAutFixingOrigin hv).hasSubst hv'A.hasSubst h2
  | step r w a π v hw hπ0 hπ1 hv ih =>
    obtain ⟨v', hv'A, _, h2⟩ := exists_inverse_of_isAutFixingOrigin hv
    obtain ⟨G, hG0, hG⟩ := exists_subst_artinSchreierSubst_eq_X hp a hπ0 hπ1.le
    have hwA := integralWithZeroConstantCoeff_of_isArtinSchreierTower (by omega : 1 ≤ p) hw
    have hAS := integralWithZeroConstantCoeff_artinSchreierSubst (by omega : 1 ≤ p) a hπ1.le
    have e : (subst (R := E) (fun m => subst w (subst (artinSchreierSubst p a π) (v m))) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) =
        subst (R := E) w ∘ subst (R := E) (artinSchreierSubst p a π) ∘ subst (R := E) v := by
      funext f
      simp only [Function.comp]
      rw [subst_comp_subst_apply (integralWithZeroConstantCoeff_of_isAutFixingOrigin hv).hasSubst hAS.hasSubst,
        subst_comp_subst_apply (integralWithZeroConstantCoeff_subst hAS (integralWithZeroConstantCoeff_of_isAutFixingOrigin hv)).hasSubst hwA.hasSubst]
    rw [e]
    exact ih.comp ((subst_injective_of_leftInverse hAS.hasSubst (hasSubst_of_constantCoeff_zero hG0) hG).comp
      (subst_injective_of_leftInverse (integralWithZeroConstantCoeff_of_isAutFixingOrigin hv).hasSubst hv'A.hasSubst h2))

theorem eq_map_subst_of_subst_tower_eq {p : ℕ} (hp : 2 ≤ p) {r : ℕ} {towT : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hT : IsArtinSchreierTower p r towT)
    (σ : E →+* E) {h s : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hh0 : ∀ m, constantCoeff (h m) = 0)
    (hs0 : ∀ m, constantCoeff (s m) = 0) (hhs : ∀ m, subst h (s m) = X m)
    (hsh : ∀ m, subst s (h m) = X m) {F tn : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E}
    (heq : subst (fun a => subst towT (map σ (h a))) tn = subst towT (map σ F)) :
    tn = map σ (subst s F) := by
  have hTA := integralWithZeroConstantCoeff_of_isArtinSchreierTower (by omega : 1 ≤ p) hT
  have hHσ : HasSubst fun m => map σ (h m) :=
    hasSubst_of_constantCoeff_zero fun m => by rw [constantCoeff_map, hh0, map_zero]
  have hSσ : HasSubst fun m => map σ (s m) :=
    hasSubst_of_constantCoeff_zero fun m => by rw [constantCoeff_map, hs0, map_zero]
  have hH : HasSubst h := hasSubst_of_constantCoeff_zero hh0
  have hS : HasSubst s := hasSubst_of_constantCoeff_zero hs0
  have key : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E, subst (fun a => subst towT (map σ (h a))) f =
      subst towT (subst (fun m => map σ (h m)) f) := fun f =>
    (subst_comp_subst_apply hHσ hTA.hasSubst f).symm
  have hl : ∀ m, subst (fun m => map σ (s m)) (map σ (h m)) = X m := fun m => by
    rw [← map_subst hS, hsh, map_X]
  have hr : ∀ m, subst (fun m => map σ (h m)) (map σ (s m)) = X m := fun m => by
    rw [← map_subst hH, hhs, map_X]
  have inj : Function.Injective fun f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E => subst towT (subst (fun m => map σ (h m)) f) :=
    (subst_injective_of_isArtinSchreierTower hp hT).comp (subst_injective_of_leftInverse hHσ hSσ hl)
  apply inj
  simp only
  rw [← key, heq, map_subst hS, subst_comp_subst_apply hSσ hHσ,
    show (fun m => subst (fun m => map σ (h m)) (map σ (s m))) = (X : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) from
      funext hr, subst_self]
  rfl

end

section
variable {E H : Type u} [NormedField E] [NormedField H] [IsUltrametricDist H]

lemma isIsometric_of_norm_sub_le (T ι : E →+* H) (hι : IsIsometric ι) {ρ : ℝ} (h1 : ρ < 1)
    (hT : ∀ a, ‖T a - ι a‖ ≤ ρ * ‖a‖) : IsIsometric T := by
  intro a
  by_cases ha : a = 0
  · simp [ha]
  have hlt : ‖T a - ι a‖ < ‖ι a‖ := by
    rw [hι]; exact (hT a).trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.2 ha) h1)
  apply le_antisymm
  · have e : T a = (T a - ι a) + ι a := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rw [← hι]; exact hlt.le)
      (hι a).le)
  · have := norm_le_norm_sub_of_norm_lt (a := ι a) (b := ι a - T a) (by rwa [norm_sub_rev])
    rw [sub_sub_cancel, hι] at this; exact this

variable [CompleteSpace H]

lemma apply_eq_of_norm_sub_le_of_forall_exists_pow_eq {p : ℕ} [Fact p.Prime] [CharP H p] (T ι : E →+* H) {ρ : ℝ} (h0 : 0 ≤ ρ)
    (h1 : ρ < 1) (hT : ∀ a, ‖T a - ι a‖ ≤ ρ * ‖a‖) {c : E} (hc : ∀ N : ℕ, ∃ d : E, d ^ (p ^ N) = c) :
    T c = ι c := by
  rw [← sub_eq_zero]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_norm_le_mul_pow (A := ‖c‖) h0 h1 (fun N => ?_)
  obtain ⟨d, hd⟩ := hc N
  rw [← hd, map_pow, map_pow, ← sub_pow_char_pow, norm_pow]
  have hN : N ≤ p ^ N := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  calc ‖T d - ι d‖ ^ p ^ N ≤ (ρ * ‖d‖) ^ p ^ N := pow_le_pow_left₀ (norm_nonneg _) (hT d) _
    _ = ρ ^ p ^ N * ‖d ^ p ^ N‖ := by rw [mul_pow, norm_pow]
    _ ≤ ρ ^ N * ‖d ^ p ^ N‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h0 h1.le hN) (norm_nonneg _)
    _ = ‖d ^ p ^ N‖ * ρ ^ N := mul_comm _ _

variable [IsUltrametricDist E]

noncomputable def evalTaylorRingHom (ι : E →+* H) (hι : IsIsometric ι) (tay : E →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E)
    (htay : ∀ a I, ‖coeff I (tay a)‖ ≤ ‖a‖) (e : Fin j → H) (he : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e) : E →+* H where
  toFun a := Desingularization.NonarchimedeanAnalysis.evalTsum e (map ι (tay a))
  map_one' := by rw [map_one, map_one, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one]
  map_mul' a b := by
    rw [map_mul, map_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul he (isBdd_map ι hι ⟨_, htay a⟩) (isBdd_map ι hι ⟨_, htay b⟩)]
  map_zero' := by rw [map_zero, map_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]
  map_add' a b := by
    rw [map_add, map_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add he (isBdd_map ι hι ⟨_, htay a⟩) (isBdd_map ι hι ⟨_, htay b⟩)]

lemma evalTaylorRingHom_apply (ι : E →+* H) (hι : IsIsometric ι) (tay : E →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E)
    (htay : ∀ a I, ‖coeff I (tay a)‖ ≤ ‖a‖) (e : Fin j → H) (he : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e) (a : E) :
    evalTaylorRingHom ι hι tay htay e he a = Desingularization.NonarchimedeanAnalysis.evalTsum e (map ι (tay a)) := rfl

end
end Desingularization.SemistableReduction.UniversalPolydiscs.ArtinSchreierFibers

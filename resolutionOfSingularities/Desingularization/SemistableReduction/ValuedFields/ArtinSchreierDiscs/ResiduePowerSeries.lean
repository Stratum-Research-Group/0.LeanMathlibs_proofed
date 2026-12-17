import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.IntegralCoefficients
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PlaneLineRestriction

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma charP_powerSeries {σ : Type} (p : ℕ) [CharP Q p] : CharP (MvPowerSeries σ Q) p :=
  charP_of_injective_algebraMap (algebraMap Q (MvPowerSeries σ Q)).injective p

lemma constantCoeff_subst {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ Q}
    (ha0 : ∀ s, constantCoeff (a s) = 0) (f : MvPowerSeries σ Q) :
    constantCoeff (subst a f) = constantCoeff f := by
  have ha := hasSubst_of_constantCoeff_zero ha0
  have e : f = C (constantCoeff f) + (f - C (constantCoeff f)) := by ring
  conv_lhs => rw [e]
  rw [subst_add ha, subst_C, map_add, constantCoeff_C,
    constantCoeff_subst_eq_zero ha ha0 (by rw [map_sub, constantCoeff_C, sub_self]), add_zero]

theorem eq_C_of_pullback {p : ℕ} [Fact p.Prime] [CharP Q p] {F : Type u} [Field F] {τ : Type}
    (φ : F →+* MvPowerSeries τ Q) (ι : F →+* Q) (hc : ∀ x, constantCoeff (φ x) = ι x)
    {σ : Type} [Fintype σ] [DecidableEq σ] (u : σ → F)
    (hu : ∀ x : F, ∃ a : (σ → Fin p) → F, x = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p)
    (hfix : ∀ m, φ (u m) = C (ι (u m))) (x : F) : φ x = C (ι x) := by
  classical
  haveI := charP_powerSeries (σ := τ) (Q := Q) p
  have key : ∀ N : ℕ, ∀ x : F, support (p ^ N) (φ x - C (ι x)) := by
    intro N
    induction N with
    | zero =>
      intro x J hJ
      have : J = 0 := (Finsupp.degree_eq_zero_iff J).1 (by simpa using hJ)
      subst this
      rw [coeff_zero_eq_constantCoeff_apply, map_sub, hc, constantCoeff_C, sub_self]
    | succ N ih =>
      intro x
      obtain ⟨a, ha⟩ := hu x
      have hmon : ∀ I : σ → Fin p, φ (∏ m, u m ^ (I m : ℕ)) = C (ι (∏ m, u m ^ (I m : ℕ))) := by
        intro I
        simp only [map_prod, map_pow, hfix]
      have e : φ x - C (ι x) = ∑ I, C (ι (∏ m, u m ^ (I m : ℕ))) * (φ (a I) - C (ι (a I))) ^ p := by
        have h1 : φ x = ∑ I, C (ι (∏ m, u m ^ (I m : ℕ))) * φ (a I) ^ p := by
          rw [ha, map_sum]; exact Finset.sum_congr rfl fun I _ => by rw [map_mul, hmon, map_pow]
        have h2 : (C (ι x) : MvPowerSeries τ Q) = ∑ I, C (ι (∏ m, u m ^ (I m : ℕ))) * C (ι (a I)) ^ p := by
          rw [ha, map_sum, map_sum]
          exact Finset.sum_congr rfl fun I _ => by rw [map_mul, map_mul, map_pow, map_pow]
        rw [h1, h2, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun I _ => by rw [sub_pow_char, mul_sub]
      rw [e]
      have : ∀ s : Finset (σ → Fin p),
          support (p ^ (N + 1)) (∑ I ∈ s, C (ι (∏ m, u m ^ (I m : ℕ))) * (φ (a I) - C (ι (a I))) ^ p) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro J _; simp
        | insert b s hb ihs =>
          rw [Finset.sum_insert hb]
          refine support.add ?_ ihs
          have h1 := (ih (a b)).pow p
          rw [← pow_succ] at h1
          exact h1.mul_left _
      exact this Finset.univ
  ext J
  have hlt : J.degree < p ^ J.degree := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have := key J.degree x J hlt
  rw [map_sub, sub_eq_zero] at this
  exact this

noncomputable def substitution {R : Type*} [CommRing R] {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ Q}
    (ha0 : ∀ s, constantCoeff (a s) = 0) (φ : R →+* MvPowerSeries σ Q) : R →+* MvPowerSeries τ Q :=
  (substAlgHom (hasSubst_of_constantCoeff_zero ha0)).toRingHom.comp φ

lemma substHom_apply {R : Type*} [CommRing R] {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ Q}
    (ha0 : ∀ s, constantCoeff (a s) = 0) (φ : R →+* MvPowerSeries σ Q) (x : R) :
    substitution ha0 φ x = subst a (φ x) := by
  simp [substitution, coe_substAlgHom]

lemma substHom_le {R : Type*} [CommRing R] {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ Q}
    (ha0 : ∀ s, constantCoeff (a s) = 0) (ha : ∀ s, IntegralityCondition (a s)) (φ : R →+* MvPowerSeries σ Q) (x : R)
    {c : ℝ} (hc : 0 ≤ c) (hx : ∀ I, ‖coeff I (φ x)‖ ≤ c) (I : τ →₀ ℕ) :
    ‖coeff I (substitution ha0 φ x)‖ ≤ c := by
  rw [substHom_apply]; exact Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints.norm_coeff_subst_le ha0 ha hc hx I

lemma substHom_constantCoeff {R : Type*} [CommRing R] {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ Q}
    (ha0 : ∀ s, constantCoeff (a s) = 0) (φ : R →+* MvPowerSeries σ Q) (x : R) :
    constantCoeff (substitution ha0 φ x) = constantCoeff (φ x) := by
  rw [substHom_apply, constantCoeff_subst ha0]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : ChartDatum p η t (j + 1) hj .flat} {W : FlowDatum Y} (Z : InitialData W)

lemma embedding_mem_baseSubfield {x : P} (hx : x ∈ Y.T.KK) : Z.E.i x ∈ Z.N₀ := by
  rw [Z.N₀_eq]; exact Subfield.mem_map.2 ⟨x, hx, rfl⟩

lemma embedding_mem_subfield {x : P} (hx : x ∈ Y.T.KK) : Z.E.i x ∈ Z.N := by
  have := Z.Z.cst ⟨Z.E.i x, embedding_mem_baseSubfield Z hx⟩ ⟨PowerSeries.C ⟨Z.E.i x, embedding_mem_baseSubfield Z hx⟩, hasBoundedCoeffs_C _⟩ rfl
  have h2 := Z.Z.mem ⟨PowerSeries.C ⟨Z.E.i x, embedding_mem_baseSubfield Z hx⟩, hasBoundedCoeffs_C _⟩
  rw [this] at h2; exact h2

lemma coeff_powerSeries_mk {R : Type*} [Semiring R] (g : ℕ → R) (I : Unit →₀ ℕ) :
    MvPowerSeries.coeff I (PowerSeries.mk g) = g (I ()) := rfl

noncomputable def formalSeries (x : Y.T.K') : {f : PowerSeries Z.N₀ // IsBounded f} :=
  ⟨PowerSeries.mk fun m => ⟨(-1) ^ m * Z.E.i ((PowerSeries.coeff m (W.ψ x) : Y.T.K') : P), by
      rw [show (-1 : Z.E.Q) ^ m * Z.E.i ((PowerSeries.coeff m (W.ψ x) : Y.T.K') : P) =
        Z.E.i ((-1) ^ m * ((PowerSeries.coeff m (W.ψ x) : Y.T.K') : P)) by simp]
      exact embedding_mem_baseSubfield Z (Y.T.le₂ (Y.T.K'.mul_mem (Y.T.K'.pow_mem (Y.T.K'.neg_mem Y.T.K'.one_mem) m)
        (PowerSeries.coeff m (W.ψ x)).2))⟩,
   ⟨‖x‖, fun I => by
      rw [coeff_powerSeries_mk]
      show ‖(-1 : Z.E.Q) ^ I () * Z.E.i _‖ ≤ _
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Z.E.iso]
      exact W.le x (I ())⟩⟩

lemma residue_powerSeries (x : Y.T.K') : Z.κ x = Z.Z.ζ (formalSeries Z x) :=
  Z.κ_eq x (formalSeries Z x) fun m => by simp [formalSeries, PowerSeries.coeff_mk]

lemma residue_mem_subfield (x : Y.T.K') : Z.κ x ∈ Z.N := by rw [residue_powerSeries]; exact Z.Z.mem _

lemma residue_mem_closure (x : Y.T.K') : Z.κ x ∈ Z.Kb := by
  rw [residue_powerSeries]
  exact Z.Kb_mem _ fun m => ⟨(-1) ^ m * PowerSeries.coeff m (W.ψ x), by simp [formalSeries, PowerSeries.coeff_mk]⟩

lemma residue_eq_embedding (x : Y.T.K') (hx : W.ψ x = PowerSeries.C x) : Z.κ x = Z.E.i x := by
  rw [residue_powerSeries]
  refine Z.Z.cst ⟨Z.E.i x, embedding_mem_baseSubfield Z (Y.T.le₂ x.2)⟩ _ ?_
  refine PowerSeries.ext fun m => Subtype.ext ?_
  rcases m with _ | m <;> simp [formalSeries, hx, PowerSeries.coeff_C]

lemma residue_basePoly (x : Y.T.K') (hx : (x : P) ∈ Y.T.P₀) : Z.κ x = Z.E.i x :=
  residue_eq_embedding Z x (W.point_invariant x hx)

lemma residue_parameter (x : Y.T.K') (hx : (x : P) = η (pointSection t hj)) :
    Z.κ x = Z.E.i x - Z.E.i W.lam * Z.b₀ := by
  have hlK : ((W.lam : Y.T.K') : P) ∈ Y.T.KK := Y.T.le₂ W.lam.2
  set a : Z.N₀ := ⟨Z.E.i x, embedding_mem_baseSubfield Z (Y.T.le₂ x.2)⟩
  set c : Z.N₀ := ⟨-Z.E.i W.lam, Z.N₀.neg_mem (embedding_mem_baseSubfield Z hlK)⟩
  let f1 : {f : PowerSeries Z.N₀ // IsBounded f} := ⟨PowerSeries.C a, hasBoundedCoeffs_C _⟩
  let fX : {f : PowerSeries Z.N₀ // IsBounded f} := ⟨PowerSeries.X, hasBoundedCoeffs_X _⟩
  let fc : {f : PowerSeries Z.N₀ // IsBounded f} := ⟨PowerSeries.C c, hasBoundedCoeffs_C _⟩
  let f2 : {f : PowerSeries Z.N₀ // IsBounded f} := ⟨PowerSeries.C c * PowerSeries.X, hasBoundedCoeffs_mul fc.2 fX.2⟩
  have e1 : (formalSeries Z x).1 = f1.1 + f2.1 := by
    refine PowerSeries.ext fun m => Subtype.ext ?_
    rcases m with _ | _ | m <;> simp [formalSeries, f1, f2, a, c, W.mv x hx, PowerSeries.coeff_C, PowerSeries.coeff_X]
  rw [residue_powerSeries, Z.Z.add f1 f2 _ e1, Z.Z.mul fc fX f2 rfl, Z.Z.cst a f1 rfl, Z.Z.cst c fc rfl,
    Z.b₀_eq fX rfl]
  simp [a, c]; ring

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PlaneLineRestriction

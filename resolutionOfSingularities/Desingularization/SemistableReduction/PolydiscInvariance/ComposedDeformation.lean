import Desingularization.SemistableReduction.PolydiscInvariance.CoordinateTranslation
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.WeightLattice
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K] {r : ℕ}

noncomputable def constAlgHom (k K : Type u) [Field k] [Field K] [Algebra k K] (σ : Type) : K →ₐ[k] MvPowerSeries σ K :=
  (Algebra.ofId K (MvPowerSeries σ K)).restrictScalars k

lemma constAlgHom_apply (σ : Type) (f : K) : constAlgHom k K σ f = C f := rfl

noncomputable def composedDeformation (θ : Fin r → (MvPowerSeries (Fin r) K ≃ₐ[k] MvPowerSeries (Fin r) K)) :
    ℕ → (K →ₐ[k] MvPowerSeries (Fin r) K)
  | 0 => constAlgHom k K (Fin r)
  | m + 1 => if h : m < r then (θ ⟨m, h⟩).toAlgHom.comp (composedDeformation θ m) else composedDeformation θ m

variable (θ : Fin r → (MvPowerSeries (Fin r) K ≃ₐ[k] MvPowerSeries (Fin r) K))

lemma composedDeformation_succ (m : ℕ) (h : m < r) (f : K) : composedDeformation θ (m + 1) f = θ ⟨m, h⟩ (composedDeformation θ m f) := by
  simp [composedDeformation, h]

lemma hasCoeffsIn_composedDeformation_of_preserves (S : AddSubgroup K) (hθ : ∀ a F, HasCoeffsIn (S : Set K) (θ a F) ↔ HasCoeffsIn (S : Set K) F) :
    ∀ m, ∀ f ∈ S, HasCoeffsIn (S : Set K) (composedDeformation θ m f) := by
  intro m
  induction m with
  | zero =>
    intro f hf d
    simp only [composedDeformation, constAlgHom_apply, coeff_C]
    split_ifs
    · exact hf
    · exact S.zero_mem
  | succ m ih =>
    intro f hf
    by_cases h : m < r
    · rw [composedDeformation_succ θ m h]; exact (hθ _ _).2 (ih f hf)
    · simp only [composedDeformation, h, dite_false]; exact ih f hf
end

section
variable {K : Type u} [Field K] [Algebra k K] {r : ℕ}
  (θ : Fin r → (MvPowerSeries (Fin r) K ≃ₐ[k] MvPowerSeries (Fin r) K))

lemma hasCoeffsIn_mul {σ : Type} (R : Subalgebra k K) {F G : MvPowerSeries σ K}
    (hF : HasCoeffsIn (R : Set K) F) (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (R : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact Subalgebra.sum_mem _ fun p _ => R.mul_mem (hF _) (hG _)

lemma composedDeformation_eq_C_of_forall_apply_C_eq (g : K) (hg : ∀ a, θ a (C g) = C g) : ∀ m, composedDeformation θ m g = C g := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    by_cases h : m < r
    · rw [composedDeformation_succ θ m h, ih, hg]
    · simp only [composedDeformation, h, dite_false]; exact ih

lemma composedDeformation_eq_ite_of_single_scaling (y : K) (b : Fin r) (hy : ∀ a, θ a (C y) = if a = b then C y * (1 + X b) else C y)
    (hX : ∀ a i, θ a (X i) = X i) : ∀ m, m ≤ r → composedDeformation θ m y = if b.val < m then C y * (1 + X b) else C y := by
  intro m
  induction m with
  | zero => intro _; simp [composedDeformation, constAlgHom_apply]
  | succ m ih =>
    intro hm
    have h : m < r := by omega
    rw [composedDeformation_succ θ m h, ih (by omega)]
    by_cases hb : b.val < m
    · have hne : (⟨m, h⟩ : Fin r) ≠ b := by intro e; rw [← e] at hb; simp at hb
      rw [if_pos hb, if_pos (by omega), map_mul, map_add, map_one, hX, hy, if_neg hne]
    · rw [if_neg hb]
      by_cases hb' : b.val = m
      · have he : (⟨m, h⟩ : Fin r) = b := Fin.ext hb'.symm
        rw [hy, if_pos he, if_pos (by omega)]
      · have hne : (⟨m, h⟩ : Fin r) ≠ b := by intro e; rw [← e] at hb'; simp at hb'
        rw [hy, if_neg hne, if_neg (by omega)]

lemma mapsToUnitMultiple_composedDeformation (R : Subalgebra k K) (t' : Fin r → SeriesAlgHom k K (Fin r))
    (hC : ∀ a f, θ a (C f) = t' a f) (hθ : ∀ a F, HasCoeffsIn (R : Set K) F → HasCoeffsIn (R : Set K) (θ a F))
    (hcc : ∀ a F, constantCoeff (θ a F) = constantCoeff F) (x : K)
    (hs : ∀ a, MapsToUnitMultiple (R : Set K) (t' a) x) : ∀ m, MapsToUnitMultiple (R : Set K) (composedDeformation θ m) x := by
  intro m
  induction m with
  | zero =>
    refine ⟨1, fun d => ?_, by simp, by simp [composedDeformation, constAlgHom_apply]⟩
    rw [coeff_one]; split_ifs
    · exact R.one_mem
    · exact R.zero_mem
  | succ m ih =>
    by_cases h : m < r
    · obtain ⟨U, hU, hU1, hE⟩ := ih
      obtain ⟨u, hu, hu1, ht⟩ := hs ⟨m, h⟩
      refine ⟨u * θ ⟨m, h⟩ U, hasCoeffsIn_mul R hu (hθ _ _ hU), ?_, ?_⟩
      · rw [map_mul, hcc, hu1, hU1, one_mul]
      · rw [composedDeformation_succ θ m h, hE, map_mul, hC, ht, mul_assoc]
    · simp only [composedDeformation, h, dite_false]; exact ih
end

section
variable {K : Type u} [Field K] [Algebra k K]

lemma constantCoeff_one_add_X {σ : Type} (i : σ) : constantCoeff (1 + X i : MvPowerSeries σ K) = 1 := by simp

noncomputable def oneAddXUnit {σ : Type} (i : σ) : (MvPowerSeries σ K)ˣ where
  val := 1 + X i
  inv := (1 + X i)⁻¹
  val_inv := MvPowerSeries.mul_inv_cancel _ (by rw [constantCoeff_one_add_X]; exact one_ne_zero)
  inv_val := MvPowerSeries.inv_mul_cancel _ (by rw [constantCoeff_one_add_X]; exact one_ne_zero)

lemma units_zpow_of_closed_under_mul {σ : Type} (P : MvPowerSeries σ K → Prop) (h1 : P 1)
    (hmul : ∀ F G, P F → P G → P (F * G)) (w : (MvPowerSeries σ K)ˣ) (hw : P w.val) (hw' : P w⁻¹.val) :
    ∀ n : ℤ, P (w ^ n).val := by
  have hpow : ∀ (v : (MvPowerSeries σ K)ˣ), P v.val → ∀ m : ℕ, P (v ^ m).val := by
    intro v hv m
    induction m with
    | zero => simpa using h1
    | succ m ih => rw [pow_succ, Units.val_mul]; exact hmul _ _ ih hv
  intro n
  cases n with
  | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hpow w hw m
  | negSucc m => rw [zpow_negSucc, ← inv_pow]; exact hpow w⁻¹ hw' (m + 1)

lemma hasCoeffsIn_oneAddXUnit_zpow (hA : CoeffSpanProperties k) {σ : Type} [DecidableEq σ] (R : Subalgebra k K) (i : σ) (n : ℤ) :
    HasCoeffsIn (R : Set K) ((oneAddXUnit i ^ n : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K) := by
  refine units_zpow_of_closed_under_mul _ ?_ (fun F G hF hG => WeightLattice.hasCoeffsIn_mul R hF hG) _ (LocalRingAtCenter.hasCoeffsIn_one_add_X R i) ?_ n
  · intro d; rw [coeff_one]; split_ifs
    · exact R.one_mem
    · exact R.zero_mem
  · have h := hA.coefIn_inv (R := R) (LocalRingAtCenter.hasCoeffsIn_one_add_X R i)
      (by rw [constantCoeff_one_add_X]; exact ⟨R.one_mem, one_ne_zero, by simp [R.one_mem]⟩)
    exact h.1

lemma constantCoeff_oneAddXUnit_zpow {σ : Type} (i : σ) (n : ℤ) :
    constantCoeff ((oneAddXUnit i ^ n : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K) = 1 := by
  refine units_zpow_of_closed_under_mul (fun F => constantCoeff F = 1) (by simp)
    (fun F G hF hG => by simp only [map_mul, hF, hG, mul_one]) _ (constantCoeff_one_add_X i) ?_ n
  have h := (oneAddXUnit (K := K) i).inv_val
  have := congrArg constantCoeff h
  rw [map_mul, map_one] at this
  show constantCoeff (oneAddXUnit (K := K) i)⁻¹.val = 1
  have h2 : constantCoeff (oneAddXUnit (K := K) i).val = 1 := constantCoeff_one_add_X i
  rw [h2, mul_one] at this
  exact this

lemma expand_eq_C_mul_prod_oneAddXUnit_zpow {j : ℕ} (G : Desingularization.LogRegularModels.TorusGrading k K j) (tor : LocalPresentation k K) (hT : IsTorusPresentation G tor) :
    ∃ h : tor.N = j, ∀ l : Fin j → ℤ, ∀ f ∈ G.pc l,
      tor.τ f = C f * ∏ i : Fin tor.N, ((oneAddXUnit i ^ l (Fin.cast h i) : (MvPowerSeries (Fin tor.N) K)ˣ) : MvPowerSeries (Fin tor.N) K) := by
  obtain ⟨_, _, h, hT⟩ := hT
  refine ⟨h, fun l f hf => ?_⟩
  have e := hT l f hf
  set Pn : MvPowerSeries (Fin tor.N) K := ∏ i : Fin tor.N, (1 + X i) ^ (-l (Fin.cast h i)).toNat
  have hPn : Pn = ((∏ i : Fin tor.N, oneAddXUnit i ^ (-l (Fin.cast h i)).toNat : (MvPowerSeries (Fin tor.N) K)ˣ) :
      MvPowerSeries (Fin tor.N) K) := by
    simp [Pn, Units.coe_prod, oneAddXUnit]
  have hPn0 : Pn ≠ 0 := by rw [hPn]; exact Units.ne_zero _
  apply mul_right_cancel₀ hPn0
  rw [e, mul_assoc]
  congr 1
  rw [hPn, ← Units.coe_prod, ← Units.val_mul, ← Finset.prod_mul_distrib]
  simp only [Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_natCast, ← zpow_add]
  have : l (Fin.cast h i) + ((-l (Fin.cast h i)).toNat : ℤ) = ((l (Fin.cast h i)).toNat : ℤ) := by omega
  rw [this, zpow_natCast, Units.val_pow_eq_pow_val]
  rfl
end

section
variable {K : Type u} [Field K] [Algebra k K]

lemma spanIn_singleton_one (R : Subalgebra k K) : Desingularization.LogRegularModels.spanIn R ({1} : Set K) = (R : Set K) := by
  ext f; exact LocalRingAtCenter.mem_spanIn_singleton_one_iff R f

theorem exists_expand_eq_subst_composedDeformation (hA : CoeffSpanProperties k) (hB : DeformationExtensionProperties k) {j r : ℕ} (G : Desingularization.LogRegularModels.TorusGrading k K j) (tor : LocalPresentation k K)
    (K₀ : IntermediateField k K) (χ : Fin r → K) {σ : Fin r → Type} [∀ a, Finite (σ a)] (t : ∀ a, SeriesAlgHom k K (σ a))
    (x : ∀ a, σ a) (hT : IsTorusPresentation G tor) (hV : IsPureTranscendentalExtension K₀.val χ) (hK₀ : ∀ f ∈ K₀, f ∈ G.pc 0)
    (hχ : ∀ a, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G (χ a))
    (ht : ∀ a, (∀ f ∈ K₀, t a f = C f) ∧ ∀ a', t a (χ a') = if a' = a then C (χ a') * (1 + X (x a)) else C (χ a')) :
    ∃ (E : SeriesAlgHom k K (Fin r)) (c : Fin r → MvPowerSeries (Fin tor.N) K) (hc : ∀ b, constantCoeff (c b) = 0),
      (∀ R : Subalgebra k K, ∀ b, HasCoeffsIn (R : Set K) (c b)) ∧ (∀ f, tor.τ f = LocalRingAtCenter.subst c hc E f) ∧
      (∀ (R : Subalgebra k K) (I : Set K), (∀ a, PreservesCoeffs (t a) (Desingularization.LogRegularModels.spanIn R I)) →
        ∀ f ∈ Desingularization.LogRegularModels.spanIn R I, HasCoeffsIn (Desingularization.LogRegularModels.spanIn R I) (E f)) ∧
      (∀ (R : Subalgebra k K) (m : K), (∀ a, PreservesCoeffs (t a) (R : Set K)) → (∀ a, MapsToUnitMultiple (R : Set K) (t a) m) →
        MapsToUnitMultiple (R : Set K) E m) := by
  classical
  have hgen : IntermediateField.adjoin k ((K₀ : Set K) ∪ Set.range χ) = ⊤ := by
    have := hV.2
    have e : Set.range K₀.val = (K₀ : Set K) := by ext z; simp
    rwa [e] at this
  have hmove : ∀ a, IsDeformation (t a) := by
    intro a
    let φ : K →ₐ[k] K :=
      { toRingHom := constantCoeff.comp (t a).toRingHom
        commutes' := fun c => by simp [MvPowerSeries.algebraMap_apply] }
    have := hB.hom_ext _ φ (AlgHom.id k K) hgen (by
      rintro f (hf | ⟨b, rfl⟩)
      · simp [φ, (ht a).1 f hf]
      · simp only [φ, AlgHom.coe_mk, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, (ht a).2 b, AlgHom.coe_id, id_eq]
        split_ifs <;> simp)
    intro f
    exact DFunLike.congr_fun this f
  let ca : ∀ a, σ a → MvPowerSeries (Fin r) K := fun a s => if s = x a then X a else 0
  have hca : ∀ a s, constantCoeff (ca a s) = 0 := by
    intro a s; simp only [ca]; split_ifs <;> simp
  have hcaR : ∀ (R : Subalgebra k K) a s, HasCoeffsIn (R : Set K) (ca a s) := by
    intro R a s; simp only [ca]; split_ifs
    · exact LocalRingAtCenter.hasCoeffsIn_X R a
    · intro d; simp [R.zero_mem]
  let t' : Fin r → SeriesAlgHom k K (Fin r) := fun a => LocalRingAtCenter.subst (ca a) (hca a) (t a)
  have ht'0 : ∀ a, ∀ f ∈ K₀, t' a f = C f := by
    intro a f hf; simp only [t']; rw [LocalRingAtCenter.subst_apply, (ht a).1 f hf, subst_C]
  have ht'χ : ∀ a b, t' a (χ b) = if a = b then C (χ b) * (1 + X b) else C (χ b) := by
    intro a b
    have ha := hasSubst_of_constantCoeff_zero (hca a)
    simp only [t']; rw [LocalRingAtCenter.subst_apply, (ht a).2 b]
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, if_pos rfl, subst_mul ha, subst_C, subst_add ha, subst_X ha, LocalRingAtCenter.subst_one _ (hca a)]
      simp [ca]
    · rw [if_neg (Ne.symm hab), if_neg hab, subst_C]
  have ht'move : ∀ a, IsDeformation (t' a) := fun a => LocalRingAtCenter.isDeformation_subst _ _ _ (hmove a)
  have ht'keep : ∀ (R : Subalgebra k K) (I : Set K) a, PreservesCoeffs (t a) (Desingularization.LogRegularModels.spanIn R I) → PreservesCoeffs (t' a) (Desingularization.LogRegularModels.spanIn R I) := by
    intro R I a hk f hf
    simp only [t']; rw [LocalRingAtCenter.subst_apply]
    exact hA.coefIn_subst (R := R) (fun s => ⟨hcaR R a s, hca a s⟩) (hk f hf)
  choose θ hθ using fun a => hB.til (t' a) (ht'move a)
  let E := composedDeformation θ r
  have hEfix : ∀ g ∈ K₀, E g = C g := fun g hg =>
    composedDeformation_eq_C_of_forall_apply_C_eq θ g (fun a => by rw [(hθ a).2.2.1, ht'0 a g hg]) r
  have hEχ : ∀ b, E (χ b) = C (χ b) * (1 + X b) := by
    intro b
    have := composedDeformation_eq_ite_of_single_scaling θ (χ b) b (fun a => by rw [(hθ a).2.2.1, ht'χ]) (fun a i => (hθ a).2.1 i) r le_rfl
    rw [if_pos b.2] at this; exact this
  choose wt hwt using hχ
  obtain ⟨hN, htor⟩ := expand_eq_C_mul_prod_oneAddXUnit_zpow G tor hT
  let c : Fin r → MvPowerSeries (Fin tor.N) K := fun b =>
    ∏ i : Fin tor.N, ((oneAddXUnit i ^ wt b (Fin.cast hN i) : (MvPowerSeries (Fin tor.N) K)ˣ) : MvPowerSeries (Fin tor.N) K) - 1
  have hc : ∀ b, constantCoeff (c b) = 0 := by
    intro b; simp only [c, map_sub, map_prod, constantCoeff_oneAddXUnit_zpow, Finset.prod_const_one, map_one, sub_self]
  have hcR : ∀ R : Subalgebra k K, ∀ b, HasCoeffsIn (R : Set K) (c b) := by
    intro R b
    have hp : ∀ s : Finset (Fin tor.N), HasCoeffsIn (R : Set K) (∏ i ∈ s,
        ((oneAddXUnit i ^ wt b (Fin.cast hN i) : (MvPowerSeries (Fin tor.N) K)ˣ) : MvPowerSeries (Fin tor.N) K)) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro d; rw [Finset.prod_empty, coeff_one]; split_ifs
        · exact R.one_mem
        · exact R.zero_mem
      | insert i s hi ih =>
        rw [Finset.prod_insert hi]; exact hasCoeffsIn_mul R (hasCoeffsIn_oneAddXUnit_zpow hA R i _) ih
    intro d
    simp only [c, map_sub, coeff_one]
    refine R.sub_mem (hp Finset.univ d) ?_
    split_ifs
    · exact R.one_mem
    · exact R.zero_mem
  haveI : IsDomain (MvPowerSeries (Fin tor.N) K) := NoZeroDivisors.to_isDomain _
  have hsub : ∀ f, tor.τ f = LocalRingAtCenter.subst c hc E f := by
    have hsa := hasSubst_of_constantCoeff_zero hc
    have := hB.hom_ext _ tor.τ (LocalRingAtCenter.subst c hc E) hgen (by
      rintro f (hf | ⟨b, rfl⟩)
      · rw [LocalRingAtCenter.subst_apply, hEfix f hf, subst_C, htor 0 f (hK₀ f hf)]
        simp
      · rw [LocalRingAtCenter.subst_apply, hEχ b, subst_mul hsa, subst_C, subst_add hsa, subst_X hsa,
          LocalRingAtCenter.subst_one c hc, htor (wt b) (χ b) (hwt b)]
        simp [c])
    intro f; exact DFunLike.congr_fun this f
  refine ⟨E, c, hc, hcR, hsub, ?_, ?_⟩
  · intro R I hk f hf
    have hS : ∀ a F, HasCoeffsIn ((Submodule.span R I).toAddSubgroup : Set K) (θ a F) ↔
        HasCoeffsIn ((Submodule.span R I).toAddSubgroup : Set K) F :=
      fun a F => (hθ a).2.2.2.2 _ (ht'keep R I a (hk a)) F
    exact hasCoeffsIn_composedDeformation_of_preserves θ (Submodule.span R I).toAddSubgroup hS r f hf
  · intro R m hk hs
    have hk' : ∀ a, PreservesCoeffs (t' a) (R : Set K) := by
      intro a
      have := ht'keep R {1} a (by rw [spanIn_singleton_one]; exact hk a)
      rwa [spanIn_singleton_one] at this
    refine mapsToUnitMultiple_composedDeformation θ R t' (fun a f => (hθ a).2.2.1 f)
      (fun a F hF => ((hθ a).2.2.2.2 R.toSubring.toAddSubgroup (hk' a) F).2 hF)
      (fun a F => (hθ a).2.2.2.1 F) m (fun a => LocalRingAtCenter.mapsToUnitMultiple_subst hA _ _ (hcaR R a) _ (hs a)) r
end

end Desingularization.SemistableReduction.CubeTranslations.WeightLattice

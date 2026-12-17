import Foliation.AllRanks.Local.LieAlgebroid.IsotropyGradedParts
import Foliation.AllRanks.Local.RuleLists.FrameDerivationStability
import Foliation.CodimOne.PowerSeries.TranscendenceBasisDualDerivations
import Foliation.Algebra.DerivationAlgebraicExtension

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

open IsLocalRing Statement.RationalCharts Slicing LieAlgebroid

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E}

def coordinateFamily (D : UniformizationData k Ω E) {np e' : ℕ} (cp : Fin np → E) (nl : Fin e' → E) : Fin np ⊕ (Fin D.numBoundary ⊕ Fin e') → E :=
  Sum.elim cp (Sum.elim D.n nl)

def IsEtaleCoordinates (D : UniformizationData k Ω E) {e' : ℕ} (nl : Fin e' → E) {np : ℕ} (cp : Fin np → E) : Prop :=
  (∀ p, cp p ∈ D.localRing) ∧ IsTranscendenceBasis k (coordinateFamily D cp nl) ∧
    ∀ θ : Derivation k E E, (∀ p, θ (cp p) ∈ D.boundaryNormalization) → (∀ i, θ (D.n i) ∈ D.boundaryNormalization) →
      (∀ l, θ (nl l) ∈ D.boundaryNormalization) → ∀ z ∈ D.boundaryNormalization, θ z ∈ D.boundaryNormalization

def EtaleCoordinatesExist : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (n ρ : ℕ) (D : UniformizationData k Ω E), D.IsValidWithoutDensity n ρ →
    ∀ (e' : ℕ) (nl : Fin e' → E) (bl : Fin e' → Fin D.numBoundary → ℤ), IsHomogeneousParameterCompletion D nl bl →
      ∃ (np : ℕ) (cp : Fin np → E), IsEtaleCoordinates D nl cp

open Classical in

def IsLogFrame (D : UniformizationData k Ω E) (n np : ℕ) (cp : Fin np → E) (τ : Fin np → Derivation k E E) (e' : ℕ)
    (nl : Fin e' → E) (bl : Fin e' → Fin D.numBoundary → ℤ) (dn : Fin D.numBoundary → Derivation k E E)
    (dl : Fin e' → Derivation k E E) : Prop :=
  np + D.numBoundary + e' = n ∧ IsHomogeneousParameterCompletion D nl bl ∧ (∀ p, cp p ∈ D.localRing) ∧
      (∀ p, (∀ z ∈ D.boundaryNormalization, τ p z ∈ D.boundaryNormalization) ∧ IsHomogeneousDerivation D 0 (τ p) ∧
        (∀ p', τ p (cp p') = if p = p' then 1 else 0) ∧ (∀ i, τ p (D.n i) = 0) ∧ ∀ l, τ p (nl l) = 0) ∧
      (∀ i, (∀ z ∈ D.boundaryNormalization, dn i z ∈ D.boundaryNormalization) ∧ IsHomogeneousDerivation D 0 (dn i) ∧ (∀ p, dn i (cp p) = 0) ∧
        (∀ i', dn i (D.n i') = if i = i' then D.n i else 0) ∧ ∀ l, dn i (nl l) = 0) ∧
      (∀ l, (∀ z ∈ D.boundaryNormalization, dl l z ∈ D.boundaryNormalization) ∧ IsHomogeneousDerivation D (-bl l) (dl l) ∧ (∀ p, dl l (cp p) = 0) ∧
        (∀ i, dl l (D.n i) = 0) ∧ ∀ l', dl l (nl l') = if l = l' then 1 else 0) ∧
      (∀ X : Derivation k E E,
        X = ∑ p, X (cp p) • τ p + ∑ i, (X (D.n i) / D.n i) • dn i + ∑ l, X (nl l) • dl l) ∧
      ∀ X : Derivation k E E, IsLogDerivation D.boundaryNormalization D.n X ↔
        (∀ p, X (cp p) ∈ D.boundaryNormalization) ∧ (∀ i, X (D.n i) / D.n i ∈ D.boundaryNormalization) ∧ ∀ l, X (nl l) ∈ D.boundaryNormalization

theorem derivation_prod_eq (θ : Derivation k E E) {ι : Type*} (s : Finset ι) (f : ι → E) (hf : ∀ i ∈ s, f i ≠ 0) :
    θ (∏ i ∈ s, f i) = (∏ i ∈ s, f i) * ∑ i ∈ s, θ (f i) / f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]
    have h0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    field_simp
    ring

theorem derivation_laurentMonomial (θ : Derivation k E E) {r : ℕ} (x : Fin r → E) (hx : ∀ i, x i ≠ 0) (β : Fin r → ℤ) :
    θ (laurentMonomial x β) = laurentMonomial x β * ∑ i, (β i : E) * (θ (x i) / x i) := by
  unfold laurentMonomial
  rw [derivation_prod_eq θ _ _ fun i _ => zpow_ne_zero _ (hx i)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz_zpow, zpow_sub_one₀ (hx i)]
  simp only [zsmul_eq_mul, smul_eq_mul]
  have h1 : x i ^ β i ≠ 0 := zpow_ne_zero _ (hx i)
  field_simp

theorem derivation_pow_of_eigen (θ : Derivation k E E) {y : E} {s : ℕ} (h : θ y = (s : E) * y) :
    θ (y ^ D.rootOrder) = ((D.rootOrder * s : ℕ) : E) * y ^ D.rootOrder := by
  rw [Derivation.leibniz_pow, h]
  simp only [nsmul_eq_mul, smul_eq_mul]
  rcases Nat.eq_zero_or_pos D.rootOrder with h0 | h0
  · simp [h0]
  · obtain ⟨m', hm'⟩ : ∃ m', D.rootOrder = m' + 1 := ⟨D.rootOrder - 1, by omega⟩
    rw [hm', Nat.add_sub_cancel, pow_succ]
    push_cast
    ring

section K

variable [CharZero k] {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) {e' : ℕ} {nl : Fin e' → E} {bl : Fin e' → Fin D.numBoundary → ℤ}
  (hP : IsHomogeneousParameterCompletion D nl bl) {np : ℕ} {cp : Fin np → E}
include hv hP

def coordinateSubfield (D : UniformizationData k Ω E) {np e' : ℕ} (cp : Fin np → E) (nl : Fin e' → E) : IntermediateField k E :=
  IntermediateField.adjoin k (Set.range cp ∪ Set.range (fun i => D.n i ^ D.rootOrder) ∪ Set.range (fun l => nl l ^ D.rootOrder))

theorem coordinateSubfield_le_K (hc : ∀ p, cp p ∈ D.localRing) : coordinateSubfield D cp nl ≤ D.K := by
  rw [coordinateSubfield, IntermediateField.adjoin_le_iff]
  rintro _ ((⟨p, rfl⟩ | ⟨i, rfl⟩) | ⟨l, rfl⟩)
  · exact mem_K_of_mem_O hv (hc p)
  · exact TerminalCase.n_pow_m_mem_K hv i
  · exact pow_mem_base_of_isHomogeneousOfDegree hv (hP.isHomogeneous l)

theorem isAlgebraic_coordinateSubfield (ht : IsTranscendenceBasis k (coordinateFamily D cp nl)) (x : E) : IsAlgebraic (coordinateSubfield D cp nl) x := by
  have hm : 0 < D.rootOrder := hv.isWeakKummerData.1
  have : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range (coordinateFamily D cp nl))) E := ht.isAlgebraic_field
  have hx : IsIntegral (IntermediateField.adjoin k (Set.range (coordinateFamily D cp nl))) x :=
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  refine RuleLists.FrameDerivation.isAlgebraic_trans_intermediateField hx fun y hy => ?_
  have hle : IntermediateField.adjoin k (Set.range (coordinateFamily D cp nl)) ≤
      (algebraicClosure (coordinateSubfield D cp nl) E).restrictScalars k := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
    rcases j with p | i | l
    · exact isAlgebraic_algebraMap (⟨cp p, IntermediateField.subset_adjoin k _ (Or.inl (Or.inl ⟨p, rfl⟩))⟩ :
        coordinateSubfield D cp nl)
    · refine IsAlgebraic.of_pow hm ?_
      exact isAlgebraic_algebraMap (⟨D.n i ^ D.rootOrder, IntermediateField.subset_adjoin k _ (Or.inl (Or.inr ⟨i, rfl⟩))⟩ :
        coordinateSubfield D cp nl)
    · refine IsAlgebraic.of_pow hm ?_
      exact isAlgebraic_algebraMap (⟨nl l ^ D.rootOrder, IntermediateField.subset_adjoin k _ (Or.inr ⟨l, rfl⟩)⟩ :
        coordinateSubfield D cp nl)
  have := hle hy
  rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff] at this
  exact this

theorem derivation_mapsTo_K_of_eigen (ht : IsTranscendenceBasis k (coordinateFamily D cp nl)) (hc : ∀ p, cp p ∈ D.localRing) (θ : Derivation k E E)
    (hθc : ∀ p, ∃ s : ℕ, θ (cp p) = s) (hθn : ∀ i, ∃ s : ℕ, θ (D.n i) = s * D.n i)
    (hθl : ∀ l, ∃ s : ℕ, θ (nl l) = s * nl l) : ∀ a ∈ D.K, θ a ∈ D.K := by
  intro a ha
  have hF : ∀ y ∈ coordinateSubfield D cp nl, θ y ∈ coordinateSubfield D cp nl := by
    apply RuleLists.FrameDerivation.derivation_mapsTo_intermediateFieldAdjoin
    rintro _ ((⟨p, rfl⟩ | ⟨i, rfl⟩) | ⟨l, rfl⟩)
    · obtain ⟨s, hs⟩ := hθc p
      rw [hs]; exact (coordinateSubfield D cp nl).natCast_mem s
    · obtain ⟨s, hs⟩ := hθn i
      rw [derivation_pow_of_eigen θ hs]
      exact (coordinateSubfield D cp nl).mul_mem ((coordinateSubfield D cp nl).natCast_mem _)
        (IntermediateField.subset_adjoin k _ (Or.inl (Or.inr ⟨i, rfl⟩)))
    · obtain ⟨s, hs⟩ := hθl l
      rw [derivation_pow_of_eigen θ hs]
      exact (coordinateSubfield D cp nl).mul_mem ((coordinateSubfield D cp nl).natCast_mem _)
        (IntermediateField.subset_adjoin k _ (Or.inr ⟨l, rfl⟩))
  exact RuleLists.FrameDerivation.derivation_mem_of_isIntegral θ (coordinateSubfield_le_K hv hP hc) hF ha (isAlgebraic_coordinateSubfield hv hP ht a).isIntegral

end K

section Main

variable [CharZero k] {n ρ : ℕ} {e' : ℕ} {nl : Fin e' → E} {bl : Fin e' → Fin D.numBoundary → ℤ} {np : ℕ}
  {cp : Fin np → E}

theorem card_coordinates_eq_trdeg (hv : D.IsValidWithoutGoodOrDensity n ρ) (ht : IsTranscendenceBasis k (coordinateFamily D cp nl)) : np + D.numBoundary + e' = n := by
  have : Algebra.IsAlgebraic D.K E := hv.isAlgebraic
  have h1 := ht.lift_cardinalMk_eq_trdeg
  have h0 : Algebra.trdeg D.K E = 0 := trdeg_eq_zero
  have h2 : Algebra.trdeg k E = Algebra.trdeg k D.K := by
    have h := trdeg_add_eq k D.K (A := E)
    rw [h0, add_zero] at h
    exact h.symm
  rw [h2, hv.trdeg_eq] at h1
  simp only [Cardinal.mk_sum, Cardinal.mk_fin, Cardinal.lift_add, Cardinal.lift_natCast, Cardinal.lift_id] at h1
  have h3 : ((np + (D.numBoundary + e') : ℕ) : Cardinal) = (n : Cardinal) := by push_cast; exact h1
  have h4 := Nat.cast_injective h3
  omega

theorem isHomogeneousDerivation_zero_of_eigen (hv : D.IsValidWithoutGoodOrDensity n ρ) (θ : Derivation k E E) (hK : ∀ a ∈ D.K, θ a ∈ D.K)
    (s : Fin D.numBoundary → E) (hs : ∀ i, s i ∈ D.K) (hn : ∀ i, θ (D.n i) = s i * D.n i) : IsHomogeneousDerivation D 0 θ := by
  have hn0 : ∀ i, D.n i ≠ 0 := TerminalCase.n_ne_zero_of_isValidWithoutGoodOrDensity hv
  rintro β z ⟨k0, hk0, rfl⟩
  refine ⟨θ k0 + k0 * ∑ i, (β i : E) * s i,
    D.K.add_mem (hK k0 hk0) (D.K.mul_mem hk0 (D.K.sum_mem fun i _ => D.K.mul_mem (D.K.intCast_mem _) (hs i))), ?_⟩
  rw [add_zero, Derivation.leibniz, derivation_laurentMonomial θ D.n hn0 β, smul_eq_mul, smul_eq_mul]
  have : ∀ i, θ (D.n i) / D.n i = s i := fun i => by rw [hn i]; field_simp [hn0 i]
  simp only [this]
  ring

theorem exists_isLogFrame (hv : D.IsValidWithoutGoodOrDensity n ρ) (hP : IsHomogeneousParameterCompletion D nl bl) (hE : IsEtaleCoordinates D nl cp) :
    ∃ (τ : Fin np → Derivation k E E) (dn : Fin D.numBoundary → Derivation k E E) (dl : Fin e' → Derivation k E E),
      IsLogFrame D n np cp τ e' nl bl dn dl := by
  classical
  obtain ⟨hc, ht, het⟩ := hE
  have hn0 : ∀ i, D.n i ≠ 0 := TerminalCase.n_ne_zero_of_isValidWithoutGoodOrDensity hv
  obtain ⟨_, nb, _, hnb, _, _, _⟩ := hP.isRegularSystem
  have hnO : ∀ i, D.n i ∈ D.boundaryNormalization := fun i => hnb i ▸ (nb i).2
  have hlO : ∀ l, nl l ∈ D.boundaryNormalization := fun l => (hP.mem_maxIdeal l).1
  have hcO : ∀ p, cp p ∈ D.boundaryNormalization := fun p => mem_boundaryNormalization_of_mem_O hv (hc p)
  set t := coordinateFamily D cp nl with htdef
  choose dual hd1 hd0 using fun s => CodimOne.PowerSeries.exists_dual_derivation_of_transcendenceBasis t ht s
  have hev : ∀ s r, dual s (t r) = if r = s then 1 else 0 := by
    intro s r; split_ifs with h
    · subst h; exact hd1 r
    · exact hd0 s r h
  have huniq : ∀ X Y : Derivation k E E, (∀ r, X (t r) = Y (t r)) → X = Y := fun X Y h =>
    Algebra.derivationEqOfEqOnTranscendenceBasis k k E E _ t ht X Y (fun c => by simp) h
  set τ : Fin np → Derivation k E E := fun p => dual (Sum.inl p) with hτ
  set dn : Fin D.numBoundary → Derivation k E E := fun i => D.n i • dual (Sum.inr (Sum.inl i)) with hdn
  set dl : Fin e' → Derivation k E E := fun l => dual (Sum.inr (Sum.inr l)) with hdl
  have tc : ∀ p, t (Sum.inl p) = cp p := fun _ => rfl
  have tn : ∀ i, t (Sum.inr (Sum.inl i)) = D.n i := fun _ => rfl
  have tl : ∀ l, t (Sum.inr (Sum.inr l)) = nl l := fun _ => rfl
  have eτc : ∀ p p', τ p (cp p') = if p = p' then 1 else 0 := by
    intro p p'; rw [← tc, hτ]; simp only; rw [hev]
    by_cases h : p = p'
    · subst h; simp
    · simp [h, Ne.symm h]
  have eτn : ∀ p i, τ p (D.n i) = 0 := by intro p i; rw [← tn, hτ]; simp only; rw [hev]; simp
  have eτl : ∀ p l, τ p (nl l) = 0 := by intro p l; rw [← tl, hτ]; simp only; rw [hev]; simp
  have ednc : ∀ i p, dn i (cp p) = 0 := by
    intro i p; rw [← tc, hdn]; simp only [Derivation.smul_apply]; rw [hev]; simp
  have ednn : ∀ i i', dn i (D.n i') = if i = i' then D.n i else 0 := by
    intro i i'; rw [hdn]; simp only [Derivation.smul_apply]; rw [← tn i', hev]
    by_cases h : i = i'
    · subst h; simp [tn]
    · simp [h, Ne.symm h]
  have ednl : ∀ i l, dn i (nl l) = 0 := by
    intro i l; rw [← tl, hdn]; simp only [Derivation.smul_apply]; rw [hev]; simp
  have edlc : ∀ l p, dl l (cp p) = 0 := by intro l p; rw [← tc, hdl]; simp only; rw [hev]; simp
  have edln : ∀ l i, dl l (D.n i) = 0 := by intro l i; rw [← tn, hdl]; simp only; rw [hev]; simp
  have edll : ∀ l l', dl l (nl l') = if l = l' then 1 else 0 := by
    intro l l'; rw [← tl, hdl]; simp only; rw [hev]
    by_cases h : l = l'
    · subst h; simp
    · simp [h, Ne.symm h]

  have ite01 : ∀ (P : Prop) [Decidable P], (if P then (1 : E) else 0) ∈ D.boundaryNormalization := by
    intro P _; split_ifs
    · exact D.boundaryNormalization.one_mem
    · exact D.boundaryNormalization.zero_mem
  have hτO : ∀ p, ∀ z ∈ D.boundaryNormalization, τ p z ∈ D.boundaryNormalization := fun p =>
    het (τ p) (fun p' => by rw [eτc]; exact ite01 _) (fun i => by rw [eτn]; exact D.boundaryNormalization.zero_mem)
      (fun l => by rw [eτl]; exact D.boundaryNormalization.zero_mem)
  have hdnO : ∀ i, ∀ z ∈ D.boundaryNormalization, dn i z ∈ D.boundaryNormalization := fun i =>
    het (dn i) (fun p => by rw [ednc]; exact D.boundaryNormalization.zero_mem)
      (fun i' => by rw [ednn]; split_ifs; exacts [hnO i, D.boundaryNormalization.zero_mem])
      (fun l => by rw [ednl]; exact D.boundaryNormalization.zero_mem)
  have hdlO : ∀ l, ∀ z ∈ D.boundaryNormalization, dl l z ∈ D.boundaryNormalization := fun l =>
    het (dl l) (fun p => by rw [edlc]; exact D.boundaryNormalization.zero_mem) (fun i => by rw [edln]; exact D.boundaryNormalization.zero_mem)
      (fun l' => by rw [edll]; exact ite01 _)

  have nat01 : ∀ (P : Prop) [Decidable P], ∃ s : ℕ, (if P then (1 : E) else 0) = (s : E) := by
    intro P _; split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  have hτK : ∀ p, ∀ a ∈ D.K, τ p a ∈ D.K := fun p =>
    derivation_mapsTo_K_of_eigen hv hP ht hc (τ p) (fun p' => by rw [eτc]; exact nat01 _) (fun i => ⟨0, by rw [eτn]; simp⟩)
      (fun l => ⟨0, by rw [eτl]; simp⟩)
  have hdnK : ∀ i, ∀ a ∈ D.K, dn i a ∈ D.K := fun i =>
    derivation_mapsTo_K_of_eigen hv hP ht hc (dn i) (fun p => ⟨0, by rw [ednc]; simp⟩)
      (fun i' => by
        rw [ednn]
        by_cases h : i = i'
        · subst h; exact ⟨1, by simp⟩
        · exact ⟨0, by simp [h]⟩)
      (fun l => ⟨0, by rw [ednl]; simp⟩)
  have hdlK : ∀ l, ∀ a ∈ D.K, (nl l • dl l) a ∈ D.K := fun l =>
    derivation_mapsTo_K_of_eigen hv hP ht hc (nl l • dl l) (fun p => ⟨0, by simp [edlc]⟩) (fun i => ⟨0, by simp [edln]⟩)
      (fun l' => by
        simp only [Derivation.smul_apply, smul_eq_mul, edll]
        by_cases h : l = l'
        · subst h; exact ⟨1, by simp⟩
        · exact ⟨0, by simp [h]⟩)

  have hform : ∀ X : Derivation k E E,
      X = ∑ p, X (cp p) • τ p + ∑ i, (X (D.n i) / D.n i) • dn i + ∑ l, X (nl l) • dl l := by
    intro X
    refine huniq _ _ fun r => ?_
    simp only [Derivation.add_apply, Foliation.AllRanks.Local.LieAlgebroid.finset_sum_smul_derivation_apply]
    rcases r with p | i | l
    · rw [tc]
      simp [eτc, ednc, edlc]
    · rw [tn]
      simp [eτn, ednn, edln]
      field_simp [hn0 i]
    · rw [tl]
      simp [eτl, ednl, edll]
  refine ⟨τ, dn, dl, card_coordinates_eq_trdeg hv ht, hP, hc, fun p => ⟨hτO p, ?_, eτc p, eτn p, eτl p⟩,
    fun i => ⟨hdnO i, ?_, ednc i, ednn i, ednl i⟩, fun l => ⟨hdlO l, ?_, edlc l, edln l, edll l⟩, hform, ?_⟩
  · exact isHomogeneousDerivation_zero_of_eigen hv (τ p) (hτK p) (fun _ => 0) (fun _ => D.K.zero_mem) (fun i => by rw [eτn]; simp)
  · refine isHomogeneousDerivation_zero_of_eigen hv (dn i) (hdnK i) (fun i' => if i = i' then 1 else 0)
      (fun i' => by split_ifs; exacts [D.K.one_mem, D.K.zero_mem]) (fun i' => ?_)
    rw [ednn]
    by_cases h : i = i'
    · subst h; simp
    · simp [h]
  ·
    have hnl0 : nl l ≠ 0 := by
      intro h0
      have := edll l l
      rw [h0, map_zero, if_pos rfl] at this
      exact zero_ne_one this
    obtain ⟨c, hcK, hce⟩ := hP.isHomogeneous l
    have hc0 : c ≠ 0 := by rintro rfl; exact hnl0 (by rw [hce, zero_mul])
    rintro β z ⟨k0, hk0, rfl⟩
    have hz : dl l (laurentMonomial D.n β) = 0 := by
      rw [derivation_laurentMonomial _ D.n hn0 β]
      simp [edln]
    have hψ := hdlK l k0 hk0
    rw [Derivation.smul_apply, smul_eq_mul] at hψ
    refine ⟨nl l * dl l k0 / c, D.K.div_mem hψ hcK, ?_⟩
    rw [Derivation.leibniz, hz, smul_eq_mul, smul_eq_mul, mul_zero, zero_add, TerminalCase.laurentMonomial_add_eq_mul hn0,
      TerminalCase.laurentMonomial_neg_eq_inv, hce]
    have hzb : laurentMonomial D.n (bl l) ≠ 0 := TerminalCase.laurentMonomial_ne_zero hn0 _
    field_simp
  · intro X
    constructor
    · rintro ⟨hX1, hX2⟩
      refine ⟨fun p => hX1 _ (hcO p), fun i => ?_, fun l => hX1 _ (hlO l)⟩
      obtain ⟨w, hw, he⟩ := hX2 i
      rw [he, mul_div_cancel_left₀ _ (hn0 i)]; exact hw
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun s hs => ?_, fun i => ⟨X (D.n i) / D.n i, h2 i, by field_simp [hn0 i]⟩⟩
      rw [hform X]
      simp only [Derivation.add_apply, Foliation.AllRanks.Local.LieAlgebroid.finset_sum_smul_derivation_apply]
      refine D.boundaryNormalization.add_mem (D.boundaryNormalization.add_mem ?_ ?_) ?_
      · exact Subalgebra.sum_mem _ fun p _ => D.boundaryNormalization.mul_mem (h1 p) (hτO p s hs)
      · exact Subalgebra.sum_mem _ fun i _ => D.boundaryNormalization.mul_mem (h2 i) (hdnO i s hs)
      · exact Subalgebra.sum_mem _ fun l _ => D.boundaryNormalization.mul_mem (h3 l) (hdlO l s hs)

end Main

end Foliation.AllRanks.Local.LieAlgebroid

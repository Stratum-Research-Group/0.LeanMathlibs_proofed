import Desingularization.LogResolution.FFiniteResolution.GroundChange.RelationIdealRename
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan

section
variable {E : Type u} [NormedField E] {m M1 m' M1' : ℕ}

lemma sum_elim_left_mapDomain_sumMap (e : Fin m ↪ Fin m') (e1 : Fin M1 ↪ Fin M1') (I : Fin m ⊕ Fin M1 →₀ ℕ) :
    ((Finsupp.mapDomain (e.sumMap e1) I).sum fun i n => Sum.elim (fun _ => n) (fun _ => 0) i) =
      I.sum fun i n => Sum.elim (fun _ => n) (fun _ => 0) i := by
  rw [Finsupp.sum_mapDomain_index (fun b => by rcases b <;> rfl) (fun b m1 m2 => by rcases b <;> simp)]
  refine Finsupp.sum_congr fun i _ => ?_
  rcases i <;> rfl

lemma sum_elim_right_mapDomain_sumMap (e : Fin m ↪ Fin m') (e1 : Fin M1 ↪ Fin M1') (I : Fin m ⊕ Fin M1 →₀ ℕ) :
    ((Finsupp.mapDomain (e.sumMap e1) I).sum fun i n => Sum.elim (fun _ => 0) (fun _ => n) i) =
      I.sum fun i n => Sum.elim (fun _ => 0) (fun _ => n) i := by
  rw [Finsupp.sum_mapDomain_index (fun b => by rcases b <;> rfl) (fun b m1 m2 => by rcases b <;> simp)]
  refine Finsupp.sum_congr fun i _ => ?_
  rcases i <;> rfl

lemma norm_coeff_rename_mul_pow_le (e : Fin m ↪ Fin m') (e1 : Fin M1 ↪ Fin M1') {G : MvPowerSeries (Fin m ⊕ Fin M1) E} {R ε r : ℝ}
    (hr : 0 ≤ r) (h : ∀ I, ‖coeff I G‖ * R ^ (I.sum fun i n => Sum.elim (fun _ => n) (fun _ => 0) i) *
      ε ^ (I.sum fun i n => Sum.elim (fun _ => 0) (fun _ => n) i) ≤ r) (K : Fin m' ⊕ Fin M1' →₀ ℕ) :
    ‖coeff K (rename (e.sumMap e1) G)‖ * R ^ (K.sum fun i n => Sum.elim (fun _ => n) (fun _ => 0) i) *
      ε ^ (K.sum fun i n => Sum.elim (fun _ => 0) (fun _ => n) i) ≤ r := by
  classical
  by_cases hK : K ∈ Set.range (Finsupp.mapDomain (e.sumMap e1))
  · obtain ⟨I, rfl⟩ := hK
    rw [← Finsupp.embDomain_eq_mapDomain, coeff_embDomain_rename, Finsupp.embDomain_eq_mapDomain,
      sum_elim_left_mapDomain_sumMap, sum_elim_right_mapDomain_sumMap]
    exact h I
  · rw [coeff_rename_eq_zero _ _ hK, norm_zero, zero_mul, zero_mul]; exact hr

lemma isWeightedRestricted_rename (e : Fin m ↪ Fin m') (e1 : Fin M1 ↪ Fin M1') {G : MvPowerSeries (Fin m ⊕ Fin M1) E} {R ε : ℝ}
    (h : IsWeightedRestricted R ε G) : IsWeightedRestricted R ε (rename (e.sumMap e1) G) := by
  classical
  intro δ hδ
  apply ((h δ hδ).image (Finsupp.mapDomain (e.sumMap e1))).subset
  intro K hK
  simp only [Set.mem_ofPred_eq] at hK
  by_cases hr : K ∈ Set.range (Finsupp.mapDomain (e.sumMap e1))
  · obtain ⟨I, rfl⟩ := hr
    have hc : coeff (Finsupp.mapDomain (e.sumMap e1) I) (rename (e.sumMap e1) G) = coeff I G := by
      rw [← Finsupp.embDomain_eq_mapDomain, coeff_embDomain_rename]
    refine ⟨I, ?_, rfl⟩
    simp only [Set.mem_ofPred_eq]
    change δ ≤ ‖coeff I G‖ * _ * _
    have := hK
    change δ ≤ ‖coeff (Finsupp.mapDomain (e.sumMap e1) I) (rename (e.sumMap e1) G)‖ * _ * _ at this
    rwa [hc, sum_elim_left_mapDomain_sumMap, sum_elim_right_mapDomain_sumMap] at this
  · exfalso
    change δ ≤ ‖coeff K (rename (e.sumMap e1) G)‖ * _ * _ at hK
    rw [coeff_rename_eq_zero _ _ hr, norm_zero, zero_mul, zero_mul] at hK
    linarith

end

section
variable {κ : Type u} [Field κ] {σ τ : Type}

lemma sub_rename_aeval_mem (f : σ → τ) (ψ : τ → MvPolynomial σ κ) (J : Ideal (MvPolynomial τ κ))
    (hgen : ∀ i, MvPolynomial.X i - MvPolynomial.rename f (ψ i) ∈ J) (P : MvPolynomial τ κ) :
    P - MvPolynomial.rename f (MvPolynomial.aeval ψ P) ∈ J := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ =>
    rw [map_add, map_add, add_sub_add_comm]; exact J.add_mem hP hQ
  | mul_X P i hP =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X]
    have : P * MvPolynomial.X i - MvPolynomial.rename f (MvPolynomial.aeval ψ P) * MvPolynomial.rename f (ψ i) =
        (P - MvPolynomial.rename f (MvPolynomial.aeval ψ P)) * MvPolynomial.X i +
          MvPolynomial.rename f (MvPolynomial.aeval ψ P) * (MvPolynomial.X i - MvPolynomial.rename f (ψ i)) := by ring
    rw [this]
    exact J.add_mem (J.mul_mem_right _ hP) (J.mul_mem_left _ (hgen i))

lemma aeval_mem_span_iff_mem_span {n n' : ℕ} (f : σ → τ) (ψ : τ → MvPolynomial σ κ) (g : Fin n → MvPolynomial σ κ)
    (g' : Fin n' → MvPolynomial τ κ)
    (hf : ∀ i, MvPolynomial.rename f (g i) ∈ Ideal.span (Set.range g'))
    (hf' : ∀ k, MvPolynomial.aeval ψ (g' k) ∈ Ideal.span (Set.range g))
    (hgen : ∀ i, MvPolynomial.X i - MvPolynomial.rename f (ψ i) ∈ Ideal.span (Set.range g'))
    (Q : MvPolynomial τ κ) :
    MvPolynomial.aeval ψ Q ∈ Ideal.span (Set.range g) ↔ Q ∈ Ideal.span (Set.range g') := by
  constructor
  · intro hQ
    have h1 := sub_rename_aeval_mem f ψ _ hgen Q
    have h2 : MvPolynomial.rename f (MvPolynomial.aeval ψ Q) ∈ Ideal.span (Set.range g') := by
      have : Ideal.span (Set.range g) ≤ (Ideal.span (Set.range g')).comap (MvPolynomial.rename f) := by
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact hf i
      exact this hQ
    have := (Ideal.span (Set.range g')).add_mem h1 h2
    rwa [sub_add_cancel] at this
  · intro hQ
    have : Ideal.span (Set.range g') ≤ (Ideal.span (Set.range g)).comap (MvPolynomial.aeval ψ).toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      exact hf' k
    exact this hQ

end

section
variable {p : ℕ} {E κ : Type u} [NormedField E] [IsUltrametricDist E] [Field κ]

noncomputable def enlargedRelations (F : FrobeniusFiniteFrame p E κ) {m' M1' : ℕ} (e : Fin F.m ↪ Fin m') (e1 : Fin F.M1 ↪ Fin M1')
    (gnew : MvPolynomial (Fin m' ⊕ Fin M1') κ) : Fin (F.nf + 1) → MvPolynomial (Fin m' ⊕ Fin M1') κ :=
  fun k => if h : (k : ℕ) < F.nf then MvPolynomial.rename (Sum.map e e1) (F.f ⟨k, h⟩) else gnew

lemma enlargedRelations_castSucc (F : FrobeniusFiniteFrame p E κ) {m' M1' : ℕ} (e : Fin F.m ↪ Fin m') (e1 : Fin F.M1 ↪ Fin M1')
    (gnew : MvPolynomial (Fin m' ⊕ Fin M1') κ) (i : Fin F.nf) :
    enlargedRelations F e e1 gnew (Fin.castSucc i) = MvPolynomial.rename (Sum.map e e1) (F.f i) := by
  simp [enlargedRelations]

lemma enlargedRelations_last (F : FrobeniusFiniteFrame p E κ) {m' M1' : ℕ} (e : Fin F.m ↪ Fin m') (e1 : Fin F.M1 ↪ Fin M1')
    (gnew : MvPolynomial (Fin m' ⊕ Fin M1') κ) : enlargedRelations F e e1 gnew (Fin.last _) = gnew := by
  simp [enlargedRelations]

noncomputable def enlarge (F : FrobeniusFiniteFrame p E κ) {m' M1' : ℕ} (M' : Matrix (Fin m') (Fin m') E) (a' : Matrix (Fin M1') (Fin m') E)
    (e : Fin F.m ↪ Fin m') (e1 : Fin F.M1 ↪ Fin M1') (hm' : 0 < m')
    (diag : ∀ i, M' i i ∈ F.P ∧ M' i i ≠ 0) (tri : ∀ i l, i < l → M' i l = 0)
    (M00 : M' ⟨0, hm'⟩ ⟨0, hm'⟩ = 1)
    (t_row : ∀ i (l : Fin m'), (l : ℕ) ≠ 0 → a' (e1 (F.tIdx i)) l = 0)
    (s0_t : ∀ i, ∃ i', F.al (F.s0 i) = a' (e1 (F.tIdx i')) ⟨0, hm'⟩)
    (hh : ∀ i, frameLinearForms M' a' (Sum.map e e1 i) = rename (e.sumMap e1) (frameLinearForms F.M F.a i))
    (gnew : MvPolynomial (Fin m' ⊕ Fin M1') κ)
    (hpb : ∀ P : MvPolynomial (Fin m' ⊕ Fin M1') κ, ∃ Q : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ,
      P - MvPolynomial.rename (Sum.map e e1) Q ∈ Ideal.span (Set.range (enlargedRelations F e e1 gnew))) : FrobeniusFiniteFrame p E κ where
  P := F.P
  perf := F.perf
  onto := F.onto
  j := F.j
  u := F.u
  opb := F.opb
  m := m'
  M := M'
  diag := diag
  tri := tri
  e0 := F.e0
  e'' := F.e''
  s0 := F.s0
  ss := F.ss
  pbst := F.pbst
  al := F.al
  al_le := F.al_le
  ρ := F.ρ
  ρ_lt := F.ρ_lt
  M1 := M1'
  a := a'
  m_pos := hm'
  nt := F.nt
  tIdx := fun i => e1 (F.tIdx i)
  t_row := t_row
  s0_t := s0_t
  ssIdx := fun b => Sum.map e e1 (F.ssIdx b)
  alT := (rename (R := E) (e.sumMap e1)).toRingHom.comp F.alT
  alT_s0 i := by simp [F.alT_s0]
  alT_ss b := by
    simp only [RingHom.coe_comp, Function.comp_apply, F.alT_ss, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [hh]
  alT_le c I := by
    classical
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    change ‖coeff I (rename (e.sumMap e1) (F.alT c))‖ ≤ 1
    rw [coeff_rename_of_embedding]
    split_ifs
    · exact F.alT_le c _
    · rw [norm_zero]; exact zero_le_one
  alT_cong R ε hR hε hε1 hρ := by
    obtain ⟨r, hr1, hr⟩ := F.alT_cong R ε hR hε hε1 hρ
    have hr0 : 0 ≤ r := le_trans (by positivity) (hr 0 0)
    refine ⟨r, hr1, fun c I => ?_⟩
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [show C (F.al c) = rename (R := E) (e.sumMap e1) (C (F.al c)) from (rename_C _ _).symm, ← map_sub]
    exact norm_coeff_rename_mul_pow_le e e1 hr0 (hr c) I
  nf := F.nf + 1
  f := enlargedRelations F e e1 gnew
  mτ := F.mτ
  Tpol := fun b => MvPolynomial.rename (Sum.map e e1) (F.Tpol b)
  pbA P := by
    obtain ⟨Q, hQ⟩ := hpb P
    obtain ⟨c, hc⟩ := F.pbA Q
    refine ⟨fun I J => MvPolynomial.rename (Sum.map e e1) (c I J), ?_⟩
    have hsp : Ideal.span (Set.range F.f) ≤
        (Ideal.span (Set.range (enlargedRelations F e e1 gnew))).comap (MvPolynomial.rename (Sum.map e e1)) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact Ideal.subset_span ⟨Fin.castSucc i, enlargedRelations_castSucc F e e1 gnew i⟩
    have h2 := hsp hc
    rw [Ideal.mem_comap] at h2
    have h3 := (Ideal.span (Set.range (enlargedRelations F e e1 gnew))).add_mem hQ h2
    convert h3 using 1
    simp only [map_sub, map_sum, map_mul, map_prod, map_pow, MvPolynomial.rename_X, Sum.map_inr]
    ring
  dg := 0
  Ibar := ∅
  alT_in R ε hR hε hε1 hρ c := by
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact isWeightedRestricted_rename e e1 (F.alT_in R ε hR hε hε1 hρ c)
  M00 := M00

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix

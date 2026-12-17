import Foliation.AllRanks.Global.InvariantIdeals.EtaleLogDerivationInclusion

universe u

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.InvariantIdeals

open Desingularization.LogRegularModels Compat.Torification
open Statement.RationalCharts

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem sum_prod_ite_fst_eq_neg {τ : Type*} [Fintype τ] [DecidableEq τ] (a : τ) (f : τ → τ → E) (hb : τ → E) :
    ∑ p : τ × τ, (if p.1 = a then -(hb p.2) else 0) * f p.1 p.2 = ∑ b, -(hb b) * f a b := by
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ ha'
    simp [ha']
  · intro h; exact absurd (Finset.mem_univ a) h

theorem foliationLogDerivationExtensions_etale_subset_span [CharZero k] (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E)
    (F : Submodule K (Derivation k K K)) (C C' : Subalgebra k E) (P : Set E) (hC : C.FG)
    (hKC : K ≤ fractionFieldIn C) (hP : P ⊆ C) (hCC' : IsEtaleOver C C') (θ : Derivation k E E)
    (hθ : θ ∈ foliationLogDerivationExtensions K F C' P) : θ ∈ derivationSpan (C' : Set E) (foliationLogDerivationExtensions K F C P) := by
  classical
  obtain ⟨h, he⟩ := hCC'
  letI : Algebra C C' := (Subalgebra.inclusion h).toRingHom.toAlgebra
  haveI : Algebra.Etale C C' := he
  haveI : Module.Flat C C' := inferInstance
  obtain ⟨hθF, hθC', hθP⟩ := (mem_foliationLogDerivationExtensions_iff K F C' P θ).1 hθ
  obtain ⟨s, hs⟩ := hC
  let x : s → E := fun i => (i : E)
  have hx : Algebra.adjoin k (Set.range x) = C := by
    have : Set.range x = (↑s : Set E) := by ext z; simp [x]
    rw [this, hs]
  have hxC : ∀ i, x i ∈ C := fun i => by rw [← hs]; exact Algebra.subset_adjoin i.2
  obtain ⟨t, htP, hPt⟩ := exists_finset_generators_spanIn C ⟨s, hs⟩ P hP
  have htC : ∀ b : t, (b : E) ∈ C := fun b => hP (htP b.2)
  have hrange : Set.range (fun b : t => (b : E)) = (↑t : Set E) := by ext z; simp
  have hmemC : ∀ r : MvPolynomial s k, MvPolynomial.aeval x r ∈ C := by
    intro r
    have : MvPolynomial.aeval x r ∈ (MvPolynomial.aeval x).range := ⟨r, rfl⟩
    rw [← Algebra.adjoin_range_eq_range_aeval, hx] at this
    exact this
  have hpoly : ∀ b : t, ∃ q : MvPolynomial s k, MvPolynomial.aeval x q = (b : E) := by
    intro b
    have : (b : E) ∈ (MvPolynomial.aeval (R := k) x).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval, hx]; exact htC b
    exact this
  choose q hq using hpoly
  let dd : t → s → E := fun a j => MvPolynomial.aeval x (MvPolynomial.pderiv j (q a))
  have hddC : ∀ a j, dd a j ∈ C := fun a j => hmemC _
  have hchain : ∀ (η : Derivation k E E) (a : t), η (a : E) = ∑ j, dd a j * η (x j) := by
    intro η a
    rw [← hq a]
    exact derivation_aeval_eq_sum_pderiv η x (q a)
  obtain ⟨L, g, hgC, hgF, hgsol⟩ := exists_linearEquations_extendedFoliation K hK F C hKC x hxC
  have hw : ∀ a : t, ∃ w : t → C', θ (a : E) = ∑ b, (w b : E) * (b : E) := by
    intro a
    have h1 : θ (a : E) ∈ spanIn C' P := hθP _ (h (htC a)) (Submodule.subset_span (htP a.2))
    have h2 : spanIn C' P ⊆ spanIn C' (Set.range (fun b : t => (b : E))) := by
      intro z hz
      change z ∈ Submodule.span C' P at hz
      change z ∈ Submodule.span C' _
      refine (Submodule.span_le.2 ?_) hz
      intro p hp
      have := spanIn_mono_ring h (hPt p hp)
      rw [hrange]
      exact this
    obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun C').1 (h2 h1)
    refine ⟨w, ?_⟩
    rw [← hw]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Subalgebra.smul_def, smul_eq_mul]
  choose w hw using hw

  let Gc : (Fin L ⊕ t) → (s ⊕ (t × t)) → E :=
    Sum.elim (fun l => Sum.elim (g l) (fun _ => 0))
      (fun a => Sum.elim (dd a) (fun p => if p.1 = a then -((p.2 : t) : E) else 0))
  have hGc : ∀ l i, Gc l i ∈ C := by
    rintro (l | a) (j | p)
    · exact hgC l j
    · exact C.zero_mem
    · exact hddC a j
    · simp only [Gc, Sum.elim_inr]
      split_ifs
      · exact C.neg_mem (htC p.2)
      · exact C.zero_mem
  let G : (Fin L ⊕ t) → (s ⊕ (t × t)) → C := fun l i => ⟨Gc l i, hGc l i⟩
  let v : (s ⊕ (t × t)) → C' :=
    Sum.elim (fun j => ⟨θ (x j), hθC' _ (h (hxC j))⟩) (fun p => w p.1 p.2)
  have hcoe : ∀ f : (s ⊕ (t × t)) → C', ((∑ i, f i : C') : E) = ∑ i, (f i : E) :=
    fun f => map_sum C'.val f Finset.univ
  have hv : ∀ l, ∑ i, algebraMap C C' (G l i) * v i = 0 := by
    intro l
    apply Subtype.ext
    rw [hcoe]
    change ∑ i, Gc l i * (v i : E) = 0
    rw [Fintype.sum_sum_type]
    rcases l with l | a
    · simp only [Gc, v, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
      exact hgF θ hθF l
    · simp only [Gc, v, Sum.elim_inl, Sum.elim_inr]
      rw [sum_prod_ite_fst_eq_neg a (fun a b => (w a b : E)) (fun b => (b : E)), ← hchain θ a, hw a]
      simp [Finset.sum_neg_distrib, mul_comm]
  obtain ⟨m, cc, uu, hsol, hvv⟩ := exists_base_solutions_of_flat G v hv
  have hsolE : ∀ t' l, ∑ i, Gc l i * (uu t' i : E) = 0 := by
    intro t' l
    have := congrArg (fun z : C => (z : E)) (hsol t' l)
    simpa [map_sum C.val] using this
  let U : Fin m → s → E := fun t' j => (uu t' (Sum.inl j) : E)
  have hδex : ∀ t' : Fin m, ∃ δ ∈ extendedFoliation K F, δ ∈ derivationsPreserving (fractionFieldIn C) ∧ ∀ j, δ (x j) = U t' j := by
    intro t'
    refine hgsol (U t') (fun j => (uu t' (Sum.inl j)).2) (fun l => ?_)
    have := hsolE t' (Sum.inl l)
    rw [Fintype.sum_sum_type] at this
    simpa [Gc, U] using this
  choose δ hδF hδP hδx using hδex
  have hδT : ∀ t', δ t' ∈ foliationLogDerivationExtensions K F C P := by
    intro t'
    have hδC : ∀ c ∈ C, δ t' c ∈ C :=
      derivation_mapsTo_of_generators C x hx (δ t') (fun j => by rw [hδx]; exact (uu t' (Sum.inl j)).2)
    rw [mem_foliationLogDerivationExtensions_iff]
    refine ⟨hδF t', hδC, fun y _ hyP => ?_⟩
    have hts : ∀ b ∈ Set.range (fun b : t => (b : E)), δ t' b ∈ spanIn C (Set.range (fun b : t => (b : E))) := by
      rintro _ ⟨a, rfl⟩
      have e1 := hsolE t' (Sum.inr a)
      rw [Fintype.sum_sum_type] at e1
      simp only [Gc, Sum.elim_inl, Sum.elim_inr] at e1
      rw [sum_prod_ite_fst_eq_neg a (fun a b => (uu t' (Sum.inr (a, b)) : E)) (fun b => (b : E))] at e1
      have e2 : δ t' (a : E) = ∑ b, (uu t' (Sum.inr (a, b)) : E) * (b : E) := by
        rw [hchain (δ t') a]
        have : ∑ j, dd a j * δ t' (x j) = ∑ j, dd a j * (uu t' (Sum.inl j) : E) := by
          refine Finset.sum_congr rfl (fun j _ => ?_); rw [hδx]
        rw [this]
        simp only [neg_mul, Finset.sum_neg_distrib] at e1
        rw [← sub_eq_zero, ← e1]
        rw [sub_eq_add_neg]
        rw [Finset.sum_congr rfl (fun b _ => mul_comm (uu t' (Sum.inr (a, b)) : E) (b : E))]
      rw [e2]
      change _ ∈ Submodule.span C _
      refine Submodule.sum_mem _ (fun b _ => ?_)
      have : (uu t' (Sum.inr (a, b)) : E) * (b : E) = uu t' (Sum.inr (a, b)) • (b : E) := by
        rw [Subalgebra.smul_def, smul_eq_mul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
    have hPs : ∀ p ∈ P, δ t' p ∈ spanIn C P := by
      intro p hp
      have h1 := derivation_mapsTo_spanIn C _ (δ t') hδC hts p (by rw [hrange]; exact hPt p hp)
      have h2 : spanIn C (Set.range (fun b : t => (b : E))) ⊆ spanIn C P := by
        rw [hrange]
        exact Submodule.span_mono htP
      exact h2 h1
    exact derivation_mapsTo_spanIn C P (δ t') hδC hPs y hyP
  refine ⟨m, fun t' => (cc t' : E), δ, fun t' => (cc t').2, hδT, ?_⟩
  apply derivation_eq_of_eq_on_generators K hK C hKC x hx
  intro j
  have e := congrArg (fun z : C' => (z : E)) (hvv (Sum.inl j))
  simp only [v, Sum.elim_inl] at e
  rw [e, derivation_finsetSum_apply]
  rw [show ((∑ t', cc t' * algebraMap C C' (uu t' (Sum.inl j)) : C') : E) =
      ∑ t', (cc t' : E) * (uu t' (Sum.inl j) : E) from map_sum C'.val _ _]
  refine Finset.sum_congr rfl (fun t' _ => ?_)
  rw [Derivation.smul_apply, smul_eq_mul, hδx]

theorem foliationLogDerivationExtensions_etale_eq_span [CharZero k] (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E)
    (F : Submodule K (Derivation k K K)) (C C' : Subalgebra k E) (P : Set E) (hC : C.FG)
    (hKC : K ≤ fractionFieldIn C) (hP : P ⊆ C) (hCC' : IsEtaleOver C C') :
    foliationLogDerivationExtensions K F C' P = derivationSpan (C' : Set E) (foliationLogDerivationExtensions K F C P) := by
  apply Set.Subset.antisymm
  · intro θ hθ
    exact foliationLogDerivationExtensions_etale_subset_span K hK F C C' P hC hKC hP hCC' θ hθ
  · rintro θ ⟨n, c, δ, hc, hδ, rfl⟩
    exact sum_smul_mem_foliationLogDerivationExtensions K F C' P c δ hc (fun i => foliationLogDerivationExtensions_subset_of_isEtaleOver K F C C' P hP hCC' _ (hδ i))

end Foliation.AllRanks.Global.InvariantIdeals

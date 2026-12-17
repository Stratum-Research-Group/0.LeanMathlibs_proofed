import Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.KernelMembership
namespace Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.KernelOfEvaluation
section

open MvPolynomial

universe u

theorem _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.isPrime_map_C {R : Type*} [CommRing R] {σ : Type*} (P : Ideal R) [hP : P.IsPrime] :
    (Ideal.map (C : R →+* MvPolynomial σ R) P).IsPrime := by
  have := RingHom.ker_isPrime (MvPolynomial.map (σ := σ) (Ideal.Quotient.mk P))
  rwa [MvPolynomial.ker_map, Ideal.mk_ker] at this

theorem _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.map_finSuccEquiv_map_C {R : Type*} [CommRing R] (k : ℕ) (I : Ideal R) :
    Ideal.map (finSuccEquiv R k).toRingEquiv
      (Ideal.map (C : R →+* MvPolynomial (Fin (k + 1)) R) I) =
      Ideal.map (Polynomial.C : MvPolynomial (Fin k) R →+* _) (Ideal.map (C : R →+* MvPolynomial (Fin k) R) I) := by
  rw [← Ideal.map_coe, Ideal.map_map, Ideal.map_map]
  congr 1
  refine RingHom.ext fun a => ?_
  have h := (finSuccEquiv R k).commutes a
  rw [MvPolynomial.algebraMap_eq] at h
  simp only [RingHom.coe_comp, Function.comp_apply]
  change finSuccEquiv R k (C a) = _
  rw [h, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]

variable {R L : Type*} [CommRing R] [CommRing L] [Algebra R L] {m : ℕ} (z : Fin m → R) (i : Fin m) (u : Fin m → L)

theorem _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.aeval_comp_fin_succ {k : ℕ} (ρ : Fin (k + 1) → Fin m) (f : MvPolynomial (Fin (k + 1)) R) :
    aeval (u ∘ ρ) f = Polynomial.eval₂ (aeval (R := R) (u ∘ ρ ∘ Fin.succ)).toRingHom (u (ρ 0)) (finSuccEquiv R k f) := by
  have : (aeval (R := R) (u ∘ ρ)).toRingHom =
      (Polynomial.eval₂RingHom (aeval (R := R) (u ∘ ρ ∘ Fin.succ)).toRingHom (u (ρ 0))).comp
      (finSuccEquiv R k).toRingEquiv.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have h := (finSuccEquiv R k).commutes r
      rw [MvPolynomial.algebraMap_eq] at h
      simp [h, Polynomial.algebraMap_apply]
    · intro j
      refine Fin.cases ?_ (fun l => ?_) j
      · simp [finSuccEquiv_X_zero]
      · simp [finSuccEquiv_X_succ]
  exact congrArg (fun φ : MvPolynomial (Fin (k + 1)) R →+* L => φ f) this

theorem _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.kernel_aeval_chart_eq (hprime : ∀ S : Set (Fin m), (Ideal.span (z '' S)).IsPrime)
    (hnot : ∀ (S : Set (Fin m)) (j : Fin m), j ∉ S → z j ∉ Ideal.span (z '' S))
    (H0 : ∀ a : R, algebraMap R L a = 0 → a ∈ Ideal.span {z i})
    (hu : ∀ j, j ≠ i → algebraMap R L (z i) * u j = algebraMap R L (z j)) :
    ∀ (k : ℕ) (ρ : Fin k → Fin m), Function.Injective ρ → (∀ l, ρ l ≠ i) →
      (∀ f : MvPolynomial (Fin k) R, aeval (u ∘ ρ) f = 0 →
        f ∈ Ideal.map (C : R →+* MvPolynomial (Fin k) R) (Ideal.span (z '' insert i (Set.range ρ)))) ∧
      (∀ f ∈ Ideal.map (C : R →+* MvPolynomial (Fin k) R) (Ideal.span (z '' insert i (Set.range ρ))),
        ∃ h : MvPolynomial (Fin k) R, aeval (u ∘ ρ) f = algebraMap R L (z i) * aeval (u ∘ ρ) h) := by
  intro k
  induction k with
  | zero =>
    intro ρ _ _
    have hS : insert i (Set.range ρ) = {i} := by
      ext j; simp
    rw [hS, Set.image_singleton, Ideal.map_span, Set.image_singleton]
    refine ⟨fun f hf => ?_, fun f hf => ?_⟩
    · rw [f.eq_C_of_isEmpty, aeval_C] at hf
      rw [f.eq_C_of_isEmpty]
      have := H0 _ hf
      rw [Ideal.mem_span_singleton] at this ⊢
      exact map_dvd C this
    · obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.1 hf
      exact ⟨g, by rw [map_mul, aeval_C, mul_comm]⟩
  | succ k ih =>
    intro ρ hinj hne
    set ρ0 := ρ ∘ Fin.succ with hρ0
    set s := ρ 0 with hs
    obtain ⟨IH1, IH2⟩ := ih ρ0 (hinj.comp (Fin.succ_injective _)) (fun l => hne _)
    set a0 := Ideal.span (z '' insert i (Set.range ρ0)) with ha0
    set J := Ideal.map (C : R →+* MvPolynomial (Fin k) R) a0 with hJ
    have : J.IsPrime := _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.isPrime_map_C a0 (hP := hprime _)
    let ev : MvPolynomial (Fin k) R →+* L := (aeval (u ∘ ρ0)).toRingHom
    have hev : ∀ g, ev g = aeval (u ∘ ρ0) g := fun g => rfl
    have hevC : ∀ r, ev (C r) = algebraMap R L r := fun r => by rw [hev, aeval_C]
    have hsS : s ∉ insert i (Set.range ρ0) := by
      rintro (h | ⟨l, hl⟩)
      · exact hne 0 h
      · exact Fin.succ_ne_zero l (hinj hl)
    have hx : ev (C (z i)) * u s = ev (C (z s)) := by rw [hevC, hevC]; exact hu s (hne 0)
    have ht : C (z i) ∈ J := Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, Set.mem_insert _ _, rfl⟩)
    have hc : C (z s) ∉ J := by
      intro h
      rw [hJ, MvPolynomial.mem_map_C_iff] at h
      have := h 0
      rw [coeff_C, if_pos rfl] at this
      exact hnot _ _ hsS this
    have H : ∀ g, ev g = 0 → g ∈ J := fun g hg => IH1 g hg
    have H2 : ∀ g ∈ J, ∃ h, ev g = ev (C (z i)) * ev h := fun g hg => by
      obtain ⟨h, e⟩ := IH2 g hg
      exact ⟨h, by rw [hevC]; exact e⟩
    have hI : Ideal.map (C : R →+* MvPolynomial (Fin k) R) (Ideal.span (z '' insert i (Set.range ρ))) =
        J ⊔ Ideal.span {C (z s)} := by
      have hr : insert i (Set.range ρ) = insert s (insert i (Set.range ρ0)) := by
        ext j
        simp only [Set.mem_insert_iff, Set.mem_range, hρ0, Function.comp_apply, hs]
        constructor
        · rintro (h | ⟨l, rfl⟩)
          · exact Or.inr (Or.inl h)
          · refine Fin.cases (Or.inl rfl) (fun l' => Or.inr (Or.inr ⟨l', rfl⟩)) l
        · rintro (h | h | ⟨l, rfl⟩)
          · exact Or.inr ⟨0, h.symm⟩
          · exact Or.inl h
          · exact Or.inr ⟨_, rfl⟩
      rw [hr, Set.image_insert_eq, Ideal.span_insert, Ideal.map_sup, Ideal.map_span, Set.image_singleton,
        sup_comm]
    have hmem : ∀ f : MvPolynomial (Fin (k + 1)) R,
        finSuccEquiv R k f ∈ Ideal.map (Polynomial.C : MvPolynomial (Fin k) R →+* _) (J ⊔ Ideal.span {C (z s)}) ↔
        f ∈ Ideal.map (C : R →+* MvPolynomial (Fin (k + 1)) R) (Ideal.span (z '' insert i (Set.range ρ))) := by
      intro f
      rw [← hI, ← _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.map_finSuccEquiv_map_C, Ideal.mem_map_of_equiv]
      constructor
      · rintro ⟨g, hg, e⟩
        rwa [← (finSuccEquiv R k).injective e]
      · intro hf; exact ⟨f, hf, rfl⟩
    refine ⟨fun f hf => ?_, fun f hf => ?_⟩
    · rw [_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.aeval_comp_fin_succ] at hf
      exact (hmem f).1 (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.mem_map_of_eval₂_eq_zero ev J (C (z i)) (C (z s)) (u s) hx ht hc H H2 _ _ rfl hf)
    · obtain ⟨h', e⟩ := _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.exists_eval₂_eq_mul_of_mem_map ev J (C (z i)) (C (z s)) (u s) hx H2 _ ((hmem f).2 hf)
      refine ⟨(finSuccEquiv R k).symm h', ?_⟩
      rw [_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.aeval_comp_fin_succ, _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.aeval_comp_fin_succ, AlgEquiv.apply_symm_apply, e, hevC]

end

end Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.KernelOfEvaluation

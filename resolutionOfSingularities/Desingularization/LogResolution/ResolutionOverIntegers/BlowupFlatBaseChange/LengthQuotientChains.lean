import Mathlib

namespace Desingularization.LogResolution.ExistenceOfResolution.IntegralOverIdealValuation

variable {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]

theorem length_quotient_ne_top_of_ne_bot (hdim : ∀ q : Ideal A, q.IsPrime → q ≠ ⊥ → q.IsMaximal)
    {J : Ideal A} (hJ : J ≠ ⊥) : Module.length A (A ⧸ J) ≠ ⊤ := by
  have : Ring.KrullDimLE 0 (A ⧸ J) := Ring.KrullDimLE.mk₀ fun I hI => by
    have h1 : (I.comap (Ideal.Quotient.mk J)).IsPrime := Ideal.comap_isPrime _ _
    have h2 : I.comap (Ideal.Quotient.mk J) ≠ ⊥ := by
      intro h
      apply hJ
      rw [eq_bot_iff]
      intro a ha
      have : a ∈ I.comap (Ideal.Quotient.mk J) := by
        rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact I.zero_mem
      rw [h] at this; exact this
    have h3 := hdim _ h1 h2
    have h4 := h3.map_of_surjective_of_ker_le (f := Ideal.Quotient.mk J)
      Ideal.Quotient.mk_surjective (Ideal.ker_le_comap _)
    rwa [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at h4
  have : IsArtinianRing (A ⧸ J) := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  rw [Module.length_eq_of_surjective (S := A) (R := A ⧸ J) (M := A ⧸ J)
    Ideal.Quotient.mk_surjective]
  exact Module.length_ne_top

theorem length_map_mkQ_eq_length_quotient_span (x : A) (hx : x ≠ 0) (J : Ideal A) (hfin : Module.length A (A ⧸ J) ≠ ⊤) :
    Module.length A (Submodule.map (Ideal.span {x} * J).mkQ J) =
      Module.length A (A ⧸ Ideal.span {x}) := by
  set xJ : Ideal A := Ideal.span {x} * J with hxJ
  have hle1 : xJ ≤ J := Ideal.mul_le_right
  have hle2 : xJ ≤ Ideal.span {x} := Ideal.mul_le_left
  have e1 : Module.length A (A ⧸ xJ) =
      Module.length A (Submodule.map xJ.mkQ J) + Module.length A (A ⧸ J) := by
    refine Module.length_eq_add_of_exact (Submodule.map xJ.mkQ J).subtype (Submodule.factor hle1)
      Subtype.val_injective (Submodule.factor_surjective hle1) ?_
    intro z
    induction z using Submodule.Quotient.induction_on with
    | H a =>
      change Submodule.Quotient.mk (p := J) a = 0 ↔ _
      rw [Submodule.Quotient.mk_eq_zero, Submodule.coe_subtype, Subtype.range_coe]
      constructor
      · intro ha; exact ⟨a, ha, rfl⟩
      · rintro ⟨b, hb, hba⟩
        have : b - a ∈ xJ := by
          rw [← Submodule.Quotient.eq]; exact hba
        have := hle1 this
        simpa using J.sub_mem hb this
  let f : (A ⧸ J) →ₗ[A] (A ⧸ xJ) := Submodule.mapQ J xJ (LinearMap.mulLeft A x)
    (fun a ha => Ideal.mul_mem_mul (Ideal.mem_span_singleton_self x) ha)
  have hf : ∀ a : A, f (Submodule.Quotient.mk a) = Submodule.Quotient.mk (x * a) := fun a => rfl
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    induction z using Submodule.Quotient.induction_on with
    | H a =>
      rw [hf, Submodule.Quotient.mk_eq_zero, hxJ, Ideal.mem_span_singleton_mul] at hz
      obtain ⟨j, hj, hja⟩ := hz
      rw [Submodule.Quotient.mk_eq_zero, ← mul_left_cancel₀ hx hja]; exact hj
  have e2 : Module.length A (A ⧸ xJ) =
      Module.length A (A ⧸ J) + Module.length A (A ⧸ Ideal.span {x}) := by
    refine Module.length_eq_add_of_exact f (Submodule.factor hle2) hinj
      (Submodule.factor_surjective hle2) ?_
    intro z
    induction z using Submodule.Quotient.induction_on with
    | H a =>
      change Submodule.Quotient.mk (p := Ideal.span {x}) a = 0 ↔ _
      rw [Submodule.Quotient.mk_eq_zero]
      constructor
      · intro ha
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
        exact ⟨Submodule.Quotient.mk c, by rw [hf, mul_comm]⟩
      · rintro ⟨w, hw⟩
        induction w using Submodule.Quotient.induction_on with
        | H c =>
          rw [hf] at hw
          have h1 : x * c - a ∈ xJ := by rw [← Submodule.Quotient.eq]; exact hw
          have h2 := hle2 h1
          have h3 : x * c ∈ Ideal.span {x} :=
            Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self x)
          simpa using (Ideal.span {x}).sub_mem h3 h2
  rw [e1] at e2
  exact WithTop.add_right_cancel hfin (e2.trans (add_comm _ _))

theorem succ_le_length_quotient_span_of_ideal_chain (x : A) (hx : x ≠ 0) (J : Ideal A) (hfin : Module.length A (A ⧸ J) ≠ ⊤)
    (r : ℕ) (N : ℕ → Ideal A) (hstep : ∀ i < r + 1, N i < N (i + 1))
    (h0 : Ideal.span {x} * J ≤ N 0) (hr : N (r + 1) ≤ J) :
    ((r + 1 : ℕ) : ℕ∞) ≤ Module.length A (A ⧸ Ideal.span {x}) := by
  rw [← length_map_mkQ_eq_length_quotient_span x hx J hfin, Module.length_submodule]
  set xJ := Ideal.span {x} * J
  have hxle : ∀ j, j ≤ r + 1 → xJ ≤ N j := by
    intro j
    induction j with
    | zero => intro _; exact h0
    | succ k ih => intro hk; exact (ih (by omega)).trans (hstep k (by omega)).le
  let g : ℕ → Submodule A (A ⧸ xJ) := fun i => Submodule.map xJ.mkQ (N i)
  have hmono : ∀ i < r + 1, g i < g (i + 1) := by
    intro i hi
    have h := hstep i hi
    refine lt_of_le_of_ne (Submodule.map_mono h.le) ?_
    intro heq
    apply h.ne
    have h2 := congrArg (Submodule.comap xJ.mkQ) heq
    simp only [g, Submodule.comap_map_mkQ] at h2
    rwa [sup_eq_right.mpr (hxle i (by omega)), sup_eq_right.mpr (hxle (i + 1) (by omega))] at h2
  let s : LTSeries (Submodule A (A ⧸ xJ)) :=
    { length := r + 1
      toFun := fun i => g i
      step := fun i => by simpa using hmono i i.isLt }
  have hlast : s.last ≤ Submodule.map xJ.mkQ J := by
    change g (r + 1) ≤ _
    exact Submodule.map_mono hr
  exact_mod_cast Order.length_le_height hlast

end Desingularization.LogResolution.ExistenceOfResolution.IntegralOverIdealValuation

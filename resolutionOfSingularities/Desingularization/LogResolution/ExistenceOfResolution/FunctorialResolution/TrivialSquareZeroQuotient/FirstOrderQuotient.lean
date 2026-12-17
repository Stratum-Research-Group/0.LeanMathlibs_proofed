import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.FirstOrderQuotient
section

open TrivSqZeroExt

universe u

section
variable {A : Type u} [CommRing A] {n : ℕ}

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.FirstOrderThickening (A : Type u) [CommRing A] (n : ℕ) := TrivSqZeroExt A (Fin n → A)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.equationElement (ξ ρ : A) (ℓ : Fin n → A) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.FirstOrderThickening A n := inl ξ + inr (ρ • ℓ)

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.FirstOrderQuotient (ξ ρ : A) (ℓ : Fin n → A) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.FirstOrderThickening A n ⧸ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.equationElement ξ ρ ℓ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.fst_equationElement (ξ ρ : A) (ℓ : Fin n → A) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.equationElement ξ ρ ℓ).fst = ξ := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.equationElement]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.snd_equationElement (ξ ρ : A) (ℓ : Fin n → A) (i : Fin n) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.equationElement ξ ρ ℓ).snd i = ρ * ℓ i := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.equationElement]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.fst_mul (x y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.FirstOrderThickening A n) : (x * y).fst = x.fst * y.fst := _root_.TrivSqZeroExt.fst_mul x y

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.snd_mul (x y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.FirstOrderThickening A n) (i : Fin n) :
    (x * y).snd i = x.fst * y.snd i + y.fst * x.snd i := by
  rw [_root_.TrivSqZeroExt.snd_mul]; simp

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.fstRingHom (A : Type u) [CommRing A] (n : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.FirstOrderThickening A n →+* A := (fstHom A A (Fin n → A)).toRingHom

@[simp] theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.fstRingHom_apply (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.FirstOrderThickening A n) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.fstRingHom A n x = x.fst := rfl

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.reduction (ξ ρ : A) (ℓ : Fin n → A) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.FirstOrderQuotient ξ ρ ℓ →+* A ⧸ Ideal.span {ξ} :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.fstRingHom A n)) (by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp only [RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.fstRingHom_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.fst_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.fst_equationElement]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.reduction_mk (ξ ρ : A) (ℓ : Fin n → A) (r : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.FirstOrderThickening A n) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.reduction ξ ρ ℓ (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ r.fst := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.exists_fst_eq_mul_of_reduction_eq_zero {ξ ρ : A} {ℓ : Fin n → A} {r : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.FirstOrderThickening A n}
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.reduction ξ ρ ℓ (Ideal.Quotient.mk _ r) = 0) :
    ∃ c, r.fst = c * ξ := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.reduction_mk, Ideal.Quotient.eq_zero_iff_mem] at h
  exact Ideal.mem_span_singleton'.1 h |>.imp fun c hc => hc.symm

open Classical in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.linearPart (ξ ρ : A) (ℓ : Fin n → A) (q : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.FirstOrderQuotient ξ ρ ℓ) (i : Fin n) : A ⧸ Ideal.span {ξ} :=
  if h : ∃ rc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.FirstOrderThickening A n × A, Ideal.Quotient.mk _ rc.1 = q ∧ rc.1.fst = rc.2 * ξ then
    Ideal.Quotient.mk _ (h.choose.1.snd i - h.choose.2 * ρ * ℓ i)
  else 0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.linearPart_eq {ξ ρ : A} {ℓ : Fin n → A} (hξ : ∀ c : A, c * ξ = 0 → c = 0) {r : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.FirstOrderThickening A n} {c : A}
    (hc : r.fst = c * ξ) (i : Fin n) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.linearPart ξ ρ ℓ (Ideal.Quotient.mk _ r) i = Ideal.Quotient.mk _ (r.snd i - c * ρ * ℓ i) := by
  have hex : ∃ rc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.FirstOrderThickening A n × A,
      Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.equationElement ξ ρ ℓ}) rc.1 = Ideal.Quotient.mk _ r ∧
      rc.1.fst = rc.2 * ξ := ⟨(r, c), rfl, hc⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.linearPart, dif_pos hex]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  set r' := hex.choose.1
  set c' := hex.choose.2
  have hmem : r' - r ∈ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.equationElement ξ ρ ℓ} := Ideal.Quotient.eq.1 h1
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 hmem
  have hf : d.fst * ξ = (c' - c) * ξ := by
    have := congrArg TrivSqZeroExt.fst hd
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.fst_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.fst_equationElement, fst_sub, h2, hc] at this
    rw [this]; ring
  have hdc : d.fst = c' - c := by
    have := hξ (d.fst - (c' - c)) (by rw [sub_mul, hf, sub_self])
    exact sub_eq_zero.1 this
  have hs : r'.snd i - r.snd i = d.fst * (ρ * ℓ i) + ξ * d.snd i := by
    have := congrFun (congrArg TrivSqZeroExt.snd hd) i
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.snd_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.snd_equationElement, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.fst_equationElement] at this
    rw [this, snd_sub, Pi.sub_apply]
  rw [Ideal.Quotient.eq]
  have : r'.snd i - c' * ρ * ℓ i - (r.snd i - c * ρ * ℓ i) = ξ * d.snd i := by
    rw [hdc] at hs; linear_combination hs
  rw [this]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.linearPart_mul {ξ ρ : A} {ℓ : Fin n → A} (hξ : ∀ c : A, c * ξ = 0 → c = 0) (x y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.FirstOrderQuotient ξ ρ ℓ)
    (hy : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.reduction ξ ρ ℓ y = 0) (i : Fin n) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.linearPart ξ ρ ℓ (x * y) i = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.reduction ξ ρ ℓ x * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.linearPart ξ ρ ℓ y i := by
  obtain ⟨rx, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨ry, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨c, hc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.exists_fst_eq_mul_of_reduction_eq_zero hy
  have hxy : (rx * ry).fst = (rx.fst * c) * ξ := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.fst_mul, hc]; ring
  rw [← map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.linearPart_eq hξ hxy, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.linearPart_eq hξ hc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.reduction_mk, ← map_mul, Ideal.Quotient.eq, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.snd_mul, hc]
  have : rx.fst * ry.snd i + c * ξ * rx.snd i - rx.fst * c * ρ * ℓ i -
      rx.fst * (ry.snd i - c * ρ * ℓ i) = ξ * (c * rx.snd i) := by ring
  rw [this]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.linearPart_add {ξ ρ : A} {ℓ : Fin n → A} (hξ : ∀ c : A, c * ξ = 0 → c = 0) (x y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.FirstOrderQuotient ξ ρ ℓ)
    (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.reduction ξ ρ ℓ x = 0) (hy : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.reduction ξ ρ ℓ y = 0) (i : Fin n) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.linearPart ξ ρ ℓ (x + y) i = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.linearPart ξ ρ ℓ x i + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.linearPart ξ ρ ℓ y i := by
  obtain ⟨rx, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨ry, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨a, ha⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.exists_fst_eq_mul_of_reduction_eq_zero hx
  obtain ⟨b, hb⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.exists_fst_eq_mul_of_reduction_eq_zero hy
  have hxy : (rx + ry).fst = (a + b) * ξ := by rw [fst_add, ha, hb]; ring
  rw [← map_add, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.linearPart_eq hξ hxy, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.linearPart_eq hξ ha, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.linearPart_eq hξ hb, ← map_add, snd_add, Pi.add_apply]
  congr 1; ring

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.componentwiseIdeal (P : Ideal A) : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.FirstOrderThickening A n) where
  carrier := {r | r.fst ∈ P ∧ ∀ i, r.snd i ∈ P}
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨by rw [fst_add]; exact P.add_mem ha hb,
      fun i => by rw [snd_add]; exact P.add_mem (ha' i) (hb' i)⟩
  zero_mem' := ⟨by simp, fun i => by simp⟩
  smul_mem' := by
    rintro c a ⟨ha, ha'⟩
    refine ⟨by rw [smul_eq_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.fst_mul]; exact P.mul_mem_left _ ha, fun i => ?_⟩
    rw [smul_eq_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.snd_mul]
    exact P.add_mem (P.mul_mem_left _ (ha' i)) (P.mul_mem_right _ ha)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.comap_fst_mul_le_componentwiseIdeal (P : Ideal A) : P.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.fstRingHom A n) * P.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.fstRingHom A n) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.componentwiseIdeal P := by
  refine Ideal.mul_le.2 fun r hr s hs => ?_
  rw [Ideal.mem_comap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.fstRingHom_apply] at hr hs
  exact ⟨by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.fst_mul]; exact P.mul_mem_left _ hs, fun i => by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.snd_mul]; exact P.add_mem (P.mul_mem_right _ hr) (P.mul_mem_right _ hs)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.linearPart_mem {ξ ρ : A} {ℓ : Fin n → A} (hξ : ∀ c : A, c * ξ = 0 → c = 0)
    (M : Ideal (A ⧸ Ideal.span {ξ}))
    (hρ : Ideal.Quotient.mk _ ρ ∈ M) {r : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.FirstOrderThickening A n} (hr : r ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.componentwiseIdeal (M.comap (Ideal.Quotient.mk _)))
    (h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.reduction ξ ρ ℓ (Ideal.Quotient.mk _ r) = 0) (i : Fin n) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.linearPart ξ ρ ℓ (Ideal.Quotient.mk _ r) i ∈ M := by
  obtain ⟨c, hc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.exists_fst_eq_mul_of_reduction_eq_zero h0
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.linearPart_eq hξ hc, map_sub, map_mul, map_mul]
  exact M.sub_mem (hr.2 i) (M.mul_mem_right _ (M.mul_mem_left _ hρ))

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.FirstOrderQuotient

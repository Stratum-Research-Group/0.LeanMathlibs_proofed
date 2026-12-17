import Foliation.Curves.LocalToGlobal.EvaluationAndLiftAlgebra

universe u

namespace Foliation.Curves.LocalToGlobal

open Polynomial Foliation.Curves.Local.Derivations Foliation.Curves.LocalToGlobal

section Generic

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isUnit_iff_coe_not_mem_of_isHenselianLocalAt {R : Subalgebra k E} {P : Set E} (hR : IsHenselianLocalAt R P) (h : R) :
    IsUnit h ↔ (h : E) ∉ P := by
  obtain ⟨inst, hm⟩ := hR
  have : IsLocalRing R := inst.toIsLocalRing
  rw [← hm h, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]

theorem zero_mem_of_isHenselianLocalAt {R : Subalgebra k E} {P : Set E} (hR : IsHenselianLocalAt R P) : (0 : E) ∈ P := by
  obtain ⟨inst, hm⟩ := hR
  exact (hm 0).1 (Ideal.zero_mem _)

theorem inv_mem_of_not_mem_of_isHenselianLocalAt {R : Subalgebra k E} {P : Set E} (hR : IsHenselianLocalAt R P) {h : E} (hh : h ∈ R)
    (hP : h ∉ P) : h⁻¹ ∈ R := by
  obtain ⟨u, hu⟩ := (Foliation.Curves.LocalToGlobal.isUnit_iff_coe_not_mem_of_isHenselianLocalAt hR ⟨h, hh⟩).2 hP
  have e : h * (((u⁻¹ : Rˣ) : R) : E) = 1 := by
    have := congrArg (fun x : R => (x : E)) u.mul_inv
    simpa [hu] using this
  rw [← eq_inv_of_mul_eq_one_right e]
  exact ((u⁻¹ : Rˣ) : R).2

theorem add_mem_of_isHenselianLocalAt {R : Subalgebra k E} {P : Set E} (hR : IsHenselianLocalAt R P) {a b : E}
    (ha : a ∈ R) (hb : b ∈ R) (haP : a ∈ P) (hbP : b ∈ P) : a + b ∈ P := by
  obtain ⟨inst, hm⟩ := hR
  exact (hm ⟨a + b, R.add_mem ha hb⟩).1
    (Ideal.add_mem _ ((hm ⟨a, ha⟩).2 haP) ((hm ⟨b, hb⟩).2 hbP))

theorem mul_mem_of_isHenselianLocalAt {R : Subalgebra k E} {P : Set E} (hR : IsHenselianLocalAt R P) {a b : E}
    (ha : a ∈ R) (hb : b ∈ R) (hbP : b ∈ P) : a * b ∈ P := by
  obtain ⟨inst, hm⟩ := hR
  exact (hm ⟨a * b, R.mul_mem ha hb⟩).1 (Ideal.mul_mem_left _ ⟨a, ha⟩ ((hm ⟨b, hb⟩).2 hbP))

theorem isHenselianLocalAt_of_le {R H : Subalgebra k E} {P : Set E} (hR : IsHenselianLocalAt R P) (hHR : H ≤ R)
    (hinv : ∀ h ∈ H, h ∉ P → h⁻¹ ∈ H)
    (hroot : ∀ f : Polynomial H, f.Monic → ∀ (a0 : H) (a : R),
      (f.map (Subalgebra.inclusion hHR).toRingHom).IsRoot a →
      (((f.derivative.eval a0 : H) : E)) ∉ P →
      ((((f.map (Subalgebra.inclusion hHR).toRingHom).derivative.eval a : R) : E)) ∉ P →
      (a : E) - (a0 : E) ∈ P → (a : E) ∈ H) :
    IsHenselianLocalAt H P := by
  have hR' := hR
  obtain ⟨instR, hmR⟩ := hR
  have : IsLocalRing R := instR.toIsLocalRing
  set ι : H →+* R := (Subalgebra.inclusion hHR).toRingHom with hι
  have hιv : ∀ h : H, ((ι h : R) : E) = (h : E) := fun _ => rfl
  have h0P : (0 : E) ∈ P := Foliation.Curves.LocalToGlobal.zero_mem_of_isHenselianLocalAt hR'
  have hunitH : ∀ h : H, IsUnit h ↔ (h : E) ∉ P := by
    intro h
    constructor
    · intro hu hP
      have hu' : IsUnit (ι h) := hu.map ι
      have : ι h ∈ IsLocalRing.maximalIdeal R := (hmR _).2 hP
      exact ((IsLocalRing.mem_maximalIdeal _).1 this) hu'
    · intro hP
      have h0 : (h : E) ≠ 0 := fun h0 => hP (h0 ▸ h0P)
      refine ⟨⟨h, ⟨(h : E)⁻¹, hinv h h.2 hP⟩, Subtype.ext (mul_inv_cancel₀ h0),
        Subtype.ext (inv_mul_cancel₀ h0)⟩, rfl⟩
  have : Nontrivial H := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  have : IsLocalRing H := IsLocalRing.of_nonunits_add fun a b ha hb => by
    rw [mem_nonunits_iff, hunitH, not_not] at ha hb ⊢
    exact Foliation.Curves.LocalToGlobal.add_mem_of_isHenselianLocalAt hR' (hHR a.2) (hHR b.2) ha hb
  have hmH : ∀ h : H, h ∈ IsLocalRing.maximalIdeal H ↔ (h : E) ∈ P := fun h => by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hunitH, not_not]
  refine ⟨⟨fun f hf a0 hev hder => ?_⟩, hmH⟩
  set fR := f.map ι with hfR
  have hfRm : fR.Monic := hf.map ι
  have hev' : fR.eval (ι a0) ∈ IsLocalRing.maximalIdeal R := by
    rw [hmR, hfR, eval_map, eval₂_hom, hιv]
    exact (hmH _).1 hev
  have hderR : IsUnit (fR.derivative.eval (ι a0)) := by
    rw [hfR, derivative_map, eval_map, eval₂_hom]
    exact hder.map ι
  obtain ⟨a, ha, haa0⟩ := HenselianLocalRing.is_henselian fR hfRm (ι a0) hev' hderR
  have hdera : ((fR.derivative.eval a : R) : E) ∉ P := by
    intro hP
    have hm1 : fR.derivative.eval a ∈ IsLocalRing.maximalIdeal R := (hmR _).2 hP
    obtain ⟨c, hc⟩ := sub_dvd_eval_sub a (ι a0) fR.derivative
    have hm2 : fR.derivative.eval a - fR.derivative.eval (ι a0) ∈ IsLocalRing.maximalIdeal R := by
      rw [hc]; exact Ideal.mul_mem_right _ _ haa0
    have hm3 : fR.derivative.eval (ι a0) ∈ IsLocalRing.maximalIdeal R := by
      have := Ideal.sub_mem _ hm1 hm2
      simpa using this
    exact ((IsLocalRing.mem_maximalIdeal _).1 hm3) hderR
  have hder0 : (((f.derivative.eval a0 : H) : E)) ∉ P := (hunitH _).1 hder
  have haa0' : (a : E) - (a0 : E) ∈ P := by
    have := (hmR _).1 haa0
    simpa [hιv] using this
  have haH : (a : E) ∈ H := hroot f hf a0 a ha hder0 hdera haa0'
  refine ⟨⟨a, haH⟩, ?_, ?_⟩
  · have hinj : Function.Injective ι := Subalgebra.inclusion_injective hHR
    show f.eval ⟨a, haH⟩ = 0
    apply hinj
    have e : ι ⟨a, haH⟩ = a := Subtype.ext rfl
    rw [← eval₂_hom, ← eval_map, ← hfR, e, _root_.map_zero]
    exact ha
  · rw [hmH]
    exact haa0'

theorem henselizationIn_le_of_inv_mem_of_root_mem {Osh : Subalgebra k E} {P C : Set E} (hR : IsHenselianLocalAt (Foliation.Curves.LocalToGlobal.henselizationIn Osh P C) P)
    (hRO : Foliation.Curves.LocalToGlobal.henselizationIn Osh P C ≤ Osh) {H : Subalgebra k E} (hHR : H ≤ Foliation.Curves.LocalToGlobal.henselizationIn Osh P C) (hCH : C ⊆ H)
    (hinv : ∀ h ∈ H, h ∉ P → h⁻¹ ∈ H)
    (hroot : ∀ f : Polynomial H, f.Monic → ∀ (a0 : H) (a : Foliation.Curves.LocalToGlobal.henselizationIn Osh P C),
      (f.map (Subalgebra.inclusion hHR).toRingHom).IsRoot a →
      (((f.derivative.eval a0 : H) : E)) ∉ P →
      ((((f.map (Subalgebra.inclusion hHR).toRingHom).derivative.eval a : Foliation.Curves.LocalToGlobal.henselizationIn Osh P C) : E)) ∉ P →
      (a : E) - (a0 : E) ∈ P → (a : E) ∈ H) :
    Foliation.Curves.LocalToGlobal.henselizationIn Osh P C ≤ H :=
  sInf_le ⟨hHR.trans hRO, hCH, Foliation.Curves.LocalToGlobal.isHenselianLocalAt_of_le hR hHR hinv hroot⟩

theorem generatingSet_subset_henselizationIn (Osh : Subalgebra k E) (P C : Set E) : C ⊆ Foliation.Curves.LocalToGlobal.henselizationIn Osh P C := fun _ hx =>
  Algebra.mem_sInf.2 fun _ hH => hH.2.1 hx

end Generic

section Der

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem derivation_apply_eval (D : Derivation k E E) (g : Polynomial E) (x : E) :
    D (g.eval x) = (g.sum fun n c => x ^ n * D c) + g.derivative.eval x * D x := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval_add, _root_.map_add, hp, hq, derivative_add, eval_add,
      sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by rw [_root_.map_add]; ring)]
    ring
  | monomial n c =>
    rw [eval_monomial, sum_monomial_index _ _ (by simp), derivative_monomial, eval_monomial,
      Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    ring

theorem derivation_mem_of_mem_henselizationIn {Osh : Subalgebra k E} {P C : Set E} (hR : IsHenselianLocalAt (Foliation.Curves.LocalToGlobal.henselizationIn Osh P C) P)
    (hRO : Foliation.Curves.LocalToGlobal.henselizationIn Osh P C ≤ Osh) (D : Derivation k E E) (J : Set E)
    (hJ0 : (0 : E) ∈ J) (hJadd : ∀ a ∈ J, ∀ b ∈ J, a + b ∈ J)
    (hJmul : ∀ r ∈ Foliation.Curves.LocalToGlobal.henselizationIn Osh P C, ∀ j ∈ J, r * j ∈ J) (hDC : ∀ c ∈ C, D c ∈ J) :
    ∀ h ∈ Foliation.Curves.LocalToGlobal.henselizationIn Osh P C, D h ∈ J := by
  have hJsum : ∀ (s : Finset ℕ) (f : ℕ → E), (∀ n ∈ s, f n ∈ J) → ∑ n ∈ s, f n ∈ J := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simpa using hJ0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact hJadd _ (hf a (Finset.mem_insert_self a s)) _ (ih fun n hn => hf n (Finset.mem_insert_of_mem hn))
  let H : Subalgebra k E :=
    { carrier := {h | h ∈ Foliation.Curves.LocalToGlobal.henselizationIn Osh P C ∧ D h ∈ J}
      mul_mem' := fun {a b} ha hb => ⟨(Foliation.Curves.LocalToGlobal.henselizationIn Osh P C).mul_mem ha.1 hb.1, by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact hJadd _ (hJmul a ha.1 _ hb.2) _ (hJmul b hb.1 _ ha.2)⟩
      one_mem' := ⟨(Foliation.Curves.LocalToGlobal.henselizationIn Osh P C).one_mem, by rw [Derivation.map_one_eq_zero]; exact hJ0⟩
      add_mem' := fun {a b} ha hb => ⟨(Foliation.Curves.LocalToGlobal.henselizationIn Osh P C).add_mem ha.1 hb.1, by
        rw [_root_.map_add]; exact hJadd _ ha.2 _ hb.2⟩
      zero_mem' := ⟨(Foliation.Curves.LocalToGlobal.henselizationIn Osh P C).zero_mem, by rw [_root_.map_zero]; exact hJ0⟩
      algebraMap_mem' := fun c => ⟨(Foliation.Curves.LocalToGlobal.henselizationIn Osh P C).algebraMap_mem c, by
        rw [Derivation.map_algebraMap]; exact hJ0⟩ }
  have hHR : H ≤ Foliation.Curves.LocalToGlobal.henselizationIn Osh P C := fun _ hh => hh.1
  have h0P : (0 : E) ∈ P := Foliation.Curves.LocalToGlobal.zero_mem_of_isHenselianLocalAt hR
  have hle : Foliation.Curves.LocalToGlobal.henselizationIn Osh P C ≤ H := by
    refine Foliation.Curves.LocalToGlobal.henselizationIn_le_of_inv_mem_of_root_mem hR hRO hHR (fun c hc => ⟨Foliation.Curves.LocalToGlobal.generatingSet_subset_henselizationIn _ _ _ hc, hDC c hc⟩) ?_ ?_
    · intro h hh hP
      have h0 : h ≠ 0 := fun h0 => hP (h0 ▸ h0P)
      have hinvR : h⁻¹ ∈ Foliation.Curves.LocalToGlobal.henselizationIn Osh P C := Foliation.Curves.LocalToGlobal.inv_mem_of_not_mem_of_isHenselianLocalAt hR hh.1 hP
      refine ⟨hinvR, ?_⟩
      have e0 : h * D h⁻¹ + h⁻¹ * D h = 0 := by
        have := D.leibniz h h⁻¹
        rw [mul_inv_cancel₀ h0, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at this
        rw [this.symm]
      have e : D h⁻¹ = -(h⁻¹ * h⁻¹) * D h := by
        calc D h⁻¹ = (h⁻¹ * h) * D h⁻¹ := by rw [inv_mul_cancel₀ h0, one_mul]
          _ = h⁻¹ * (h * D h⁻¹ + h⁻¹ * D h) - h⁻¹ * h⁻¹ * D h := by ring
          _ = -(h⁻¹ * h⁻¹) * D h := by rw [e0]; ring
      rw [e]
      exact hJmul _ ((Foliation.Curves.LocalToGlobal.henselizationIn Osh P C).neg_mem ((Foliation.Curves.LocalToGlobal.henselizationIn Osh P C).mul_mem hinvR hinvR)) _ hh.2
    · intro f hf a0 a ha hd0 hda haa0
      refine ⟨a.2, ?_⟩
      set ι : H →+* Foliation.Curves.LocalToGlobal.henselizationIn Osh P C := (Subalgebra.inclusion hHR).toRingHom with hι
      set g : Polynomial E := f.map (algebraMap H E) with hg
      have hcomp : (algebraMap (Foliation.Curves.LocalToGlobal.henselizationIn Osh P C) E).comp ι = algebraMap H E := RingHom.ext fun _ => rfl
      have hev : ∀ (p : Polynomial H) (x : Foliation.Curves.LocalToGlobal.henselizationIn Osh P C),
          (((p.map ι).eval x : Foliation.Curves.LocalToGlobal.henselizationIn Osh P C) : E) = (p.map (algebraMap H E)).eval (x : E) := by
        intro p x
        have : algebraMap (Foliation.Curves.LocalToGlobal.henselizationIn Osh P C) E ((p.map ι).eval x) =
            ((p.map ι).map (algebraMap (Foliation.Curves.LocalToGlobal.henselizationIn Osh P C) E)).eval (algebraMap (Foliation.Curves.LocalToGlobal.henselizationIn Osh P C) E x) := by
          rw [eval_map (f := algebraMap (Foliation.Curves.LocalToGlobal.henselizationIn Osh P C) E), eval₂_hom]
        rw [map_map, hcomp] at this
        exact this
      have hroot0 : g.eval (a : E) = 0 := by
        rw [hg, ← hev, ha.eq_zero]; rfl
      have hderg : g.derivative.eval (a : E) ∉ P := by
        rw [hg, derivative_map, ← hev]
        rw [derivative_map] at hda
        exact hda
      have hgR : g.derivative.eval (a : E) ∈ Foliation.Curves.LocalToGlobal.henselizationIn Osh P C := by
        rw [hg, derivative_map, ← hev]
        exact Subtype.prop _
      have hsum : (g.sum fun n c => (a : E) ^ n * D c) ∈ J := by
        refine hJsum _ _ fun n _ => hJmul _ ((Foliation.Curves.LocalToGlobal.henselizationIn Osh P C).pow_mem a.2 n) _ ?_
        rw [hg, coeff_map]
        exact (f.coeff n).2.2
      have hkey := Foliation.Curves.LocalToGlobal.derivation_apply_eval D g (a : E)
      rw [hroot0, _root_.map_zero] at hkey
      have h1 : g.derivative.eval (a : E) * D a ∈ J := by
        have : g.derivative.eval (a : E) * D a = (-1) * (g.sum fun n c => (a : E) ^ n * D c) := by
          linear_combination -hkey
        rw [this]
        exact hJmul _ ((Foliation.Curves.LocalToGlobal.henselizationIn Osh P C).neg_mem (Foliation.Curves.LocalToGlobal.henselizationIn Osh P C).one_mem) _ hsum
      have hne : g.derivative.eval (a : E) ≠ 0 := fun h0 => hderg (h0 ▸ h0P)
      have : D a = (g.derivative.eval (a : E))⁻¹ * (g.derivative.eval (a : E) * D a) := by
        rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      rw [this]
      exact hJmul _ (Foliation.Curves.LocalToGlobal.inv_mem_of_not_mem_of_isHenselianLocalAt hR hgR hderg) _ h1
  exact fun h hh => (hle hh).2

end Der

section Ball

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

variable (Ω) in

def closedUnitBallSubring : Subring Ω where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

theorem mem_closedUnitBallSubring {x : Ω} : x ∈ Foliation.Curves.LocalToGlobal.closedUnitBallSubring Ω ↔ ‖x‖ ≤ 1 := Iff.rfl

theorem exists_map_closedUnitBallSubring_subtype_eq (F : Polynomial Ω) (hF : ∀ i, ‖F.coeff i‖ ≤ 1) :
    ∃ G : Polynomial (Foliation.Curves.LocalToGlobal.closedUnitBallSubring Ω), G.map (Foliation.Curves.LocalToGlobal.closedUnitBallSubring Ω).subtype = F := by
  refine ⟨F.toSubring (Foliation.Curves.LocalToGlobal.closedUnitBallSubring Ω) fun c hc => ?_, map_toSubring _ _ _⟩
  obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hc
  exact hF n

theorem eval_map_closedUnitBallSubring_subtype (G : Polynomial (Foliation.Curves.LocalToGlobal.closedUnitBallSubring Ω)) (x : Foliation.Curves.LocalToGlobal.closedUnitBallSubring Ω) :
    (G.map (Foliation.Curves.LocalToGlobal.closedUnitBallSubring Ω).subtype).eval (x : Ω) = ((G.eval x : Foliation.Curves.LocalToGlobal.closedUnitBallSubring Ω) : Ω) := by
  rw [eval_map]
  exact eval₂_hom (Foliation.Curves.LocalToGlobal.closedUnitBallSubring Ω).subtype x

theorem norm_eval_le_one_of_norm_coeff_le_one_of_norm_le_one (F : Polynomial Ω) (hF : ∀ i, ‖F.coeff i‖ ≤ 1) {x : Ω} (hx : ‖x‖ ≤ 1) :
    ‖F.eval x‖ ≤ 1 := by
  obtain ⟨G, rfl⟩ := Foliation.Curves.LocalToGlobal.exists_map_closedUnitBallSubring_subtype_eq F hF
  have hx' : x ∈ Foliation.Curves.LocalToGlobal.closedUnitBallSubring Ω := hx
  rw [show x = ((⟨x, hx'⟩ : Foliation.Curves.LocalToGlobal.closedUnitBallSubring Ω) : Ω) from rfl, Foliation.Curves.LocalToGlobal.eval_map_closedUnitBallSubring_subtype]
  exact (G.eval ⟨x, hx'⟩).2

theorem norm_coeff_derivative_le_one (F : Polynomial Ω) (hF : ∀ i, ‖F.coeff i‖ ≤ 1) (i : ℕ) :
    ‖F.derivative.coeff i‖ ≤ 1 := by
  obtain ⟨G, rfl⟩ := Foliation.Curves.LocalToGlobal.exists_map_closedUnitBallSubring_subtype_eq F hF
  rw [derivative_map, coeff_map]
  exact (G.derivative.coeff i).2

theorem norm_eval_sub_eval_le_of_norm_coeff_le_one (F : Polynomial Ω) (hF : ∀ i, ‖F.coeff i‖ ≤ 1) {x y : Ω} (hx : ‖x‖ ≤ 1)
    (hy : ‖y‖ ≤ 1) : ‖F.eval x - F.eval y‖ ≤ ‖x - y‖ := by
  obtain ⟨G, rfl⟩ := Foliation.Curves.LocalToGlobal.exists_map_closedUnitBallSubring_subtype_eq F hF
  have hx' : x ∈ Foliation.Curves.LocalToGlobal.closedUnitBallSubring Ω := hx
  have hy' : y ∈ Foliation.Curves.LocalToGlobal.closedUnitBallSubring Ω := hy
  obtain ⟨c, hc⟩ := sub_dvd_eval_sub (⟨x, hx'⟩ : Foliation.Curves.LocalToGlobal.closedUnitBallSubring Ω) ⟨y, hy'⟩ G
  have e : ((G.eval ⟨x, hx'⟩ : Foliation.Curves.LocalToGlobal.closedUnitBallSubring Ω) : Ω) - ((G.eval ⟨y, hy'⟩ : Foliation.Curves.LocalToGlobal.closedUnitBallSubring Ω) : Ω) = (x - y) * (c : Ω) := by
    have := congrArg (fun z : Foliation.Curves.LocalToGlobal.closedUnitBallSubring Ω => (z : Ω)) hc
    push_cast at this
    exact this
  have hxv : (G.map (Foliation.Curves.LocalToGlobal.closedUnitBallSubring Ω).subtype).eval x = ((G.eval ⟨x, hx'⟩ : Foliation.Curves.LocalToGlobal.closedUnitBallSubring Ω) : Ω) :=
    Foliation.Curves.LocalToGlobal.eval_map_closedUnitBallSubring_subtype G ⟨x, hx'⟩
  have hyv : (G.map (Foliation.Curves.LocalToGlobal.closedUnitBallSubring Ω).subtype).eval y = ((G.eval ⟨y, hy'⟩ : Foliation.Curves.LocalToGlobal.closedUnitBallSubring Ω) : Ω) :=
    Foliation.Curves.LocalToGlobal.eval_map_closedUnitBallSubring_subtype G ⟨y, hy'⟩
  rw [hxv, hyv, e, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) c.2

theorem eq_of_eval_eq_zero_of_norm_derivative_eq_one (F : Polynomial Ω) (hF : ∀ i, ‖F.coeff i‖ ≤ 1) {x y : Ω} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hxy : ‖y - x‖ < 1) (hFx : F.eval x = 0) (hFy : F.eval y = 0) (hd : ‖F.derivative.eval x‖ = 1) :
    y = x := by
  obtain ⟨G, rfl⟩ := Foliation.Curves.LocalToGlobal.exists_map_closedUnitBallSubring_subtype_eq F hF
  have hx' : x ∈ Foliation.Curves.LocalToGlobal.closedUnitBallSubring Ω := hx
  have hy' : y ∈ Foliation.Curves.LocalToGlobal.closedUnitBallSubring Ω := hy
  have hyx : y - x ∈ Foliation.Curves.LocalToGlobal.closedUnitBallSubring Ω := hxy.le
  obtain ⟨kk, hk⟩ := binomExpansion G ⟨x, hx'⟩ ⟨y - x, hyx⟩
  have ex : (⟨x, hx'⟩ : Foliation.Curves.LocalToGlobal.closedUnitBallSubring Ω) + ⟨y - x, hyx⟩ = ⟨y, hy'⟩ := Subtype.ext (by simp)
  rw [ex] at hk
  have e : ((G.eval ⟨y, hy'⟩ : Foliation.Curves.LocalToGlobal.closedUnitBallSubring Ω) : Ω) = ((G.eval ⟨x, hx'⟩ : Foliation.Curves.LocalToGlobal.closedUnitBallSubring Ω) : Ω) +
      ((G.derivative.eval ⟨x, hx'⟩ : Foliation.Curves.LocalToGlobal.closedUnitBallSubring Ω) : Ω) * (y - x) + (kk : Ω) * (y - x) ^ 2 := by
    have := congrArg (fun z : Foliation.Curves.LocalToGlobal.closedUnitBallSubring Ω => (z : Ω)) hk
    push_cast at this
    exact this
  have hxv : (G.map (Foliation.Curves.LocalToGlobal.closedUnitBallSubring Ω).subtype).eval x = ((G.eval ⟨x, hx'⟩ : Foliation.Curves.LocalToGlobal.closedUnitBallSubring Ω) : Ω) :=
    Foliation.Curves.LocalToGlobal.eval_map_closedUnitBallSubring_subtype G ⟨x, hx'⟩
  have hyv : (G.map (Foliation.Curves.LocalToGlobal.closedUnitBallSubring Ω).subtype).eval y = ((G.eval ⟨y, hy'⟩ : Foliation.Curves.LocalToGlobal.closedUnitBallSubring Ω) : Ω) :=
    Foliation.Curves.LocalToGlobal.eval_map_closedUnitBallSubring_subtype G ⟨y, hy'⟩
  have hdv : (G.derivative.map (Foliation.Curves.LocalToGlobal.closedUnitBallSubring Ω).subtype).eval x = ((G.derivative.eval ⟨x, hx'⟩ : Foliation.Curves.LocalToGlobal.closedUnitBallSubring Ω) : Ω) :=
    Foliation.Curves.LocalToGlobal.eval_map_closedUnitBallSubring_subtype G.derivative ⟨x, hx'⟩
  rw [hxv] at hFx
  rw [hyv] at hFy
  rw [derivative_map, hdv] at hd
  rw [hFy, hFx, zero_add] at e
  by_contra hne
  have hne' : y - x ≠ 0 := sub_ne_zero.2 hne
  have e2 : ((G.derivative.eval ⟨x, hx'⟩ : Foliation.Curves.LocalToGlobal.closedUnitBallSubring Ω) : Ω) = -((kk : Ω) * (y - x)) := by
    have : (y - x) * (((G.derivative.eval ⟨x, hx'⟩ : Foliation.Curves.LocalToGlobal.closedUnitBallSubring Ω) : Ω) + (kk : Ω) * (y - x)) = 0 := by
      linear_combination -e
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hne'
    · linear_combination h
  rw [e2, norm_neg, norm_mul] at hd
  have : ‖(kk : Ω)‖ * ‖y - x‖ < 1 := by
    calc ‖(kk : Ω)‖ * ‖y - x‖ ≤ 1 * ‖y - x‖ := mul_le_mul_of_nonneg_right kk.2 (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hxy
  linarith

end Ball

section Ev

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

variable {S : StrictHenselianSetting k Ω E}

noncomputable def residueEvalRingHom (hS : S.IsStandard) (A : Subalgebra k E) (hA : A ≤ S.strictHenselization) : A →+* Ω where
  toFun x := S.residueEval x
  map_one' := ev_one hS
  map_mul' x y := hS.residueEval_mul _ (hA x.2) _ (hA y.2)
  map_zero' := ev_zero hS
  map_add' x y := hS.residueEval_add _ (hA x.2) _ (hA y.2)

theorem residueEvalRingHom_apply (hS : S.IsStandard) (A : Subalgebra k E) (hA : A ≤ S.strictHenselization) (x : A) :
    Foliation.Curves.LocalToGlobal.residueEvalRingHom hS A hA x = S.residueEval x := rfl

theorem residueEval_mem_of_mem_henselizationIn (hS : S.IsStandard) {B : Subalgebra k Ω} (hB : IsDominatedHenselianSubring B) {C : Set E}
    (hR : IsHenselianLocalAt (Foliation.Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C) S.positiveValuationSet) (hRO : Foliation.Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C ≤ S.strictHenselization)
    (hC : ∀ c ∈ C, S.residueEval c ∈ B) : ∀ h ∈ Foliation.Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C, S.residueEval h ∈ B := by
  have hBn : ∀ x ∈ B, ‖x‖ ≤ 1 := hB.1.1
  let H : Subalgebra k E :=
    { carrier := {h | h ∈ Foliation.Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C ∧ S.residueEval h ∈ B}
      mul_mem' := fun {a b} ha hb => ⟨(Foliation.Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C).mul_mem ha.1 hb.1, by
        rw [hS.residueEval_mul _ (hRO ha.1) _ (hRO hb.1)]; exact B.mul_mem ha.2 hb.2⟩
      one_mem' := ⟨(Foliation.Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C).one_mem, by rw [ev_one hS]; exact B.one_mem⟩
      add_mem' := fun {a b} ha hb => ⟨(Foliation.Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C).add_mem ha.1 hb.1, by
        rw [hS.residueEval_add _ (hRO ha.1) _ (hRO hb.1)]; exact B.add_mem ha.2 hb.2⟩
      zero_mem' := ⟨(Foliation.Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C).zero_mem, by rw [ev_zero hS]; exact B.zero_mem⟩
      algebraMap_mem' := fun c => ⟨(Foliation.Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C).algebraMap_mem c, by
        rw [hS.residueEval_algebraMap]; exact B.algebraMap_mem c⟩ }
  have hHR : H ≤ Foliation.Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C := fun _ hh => hh.1
  have hle : Foliation.Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C ≤ H := by
    refine Foliation.Curves.LocalToGlobal.henselizationIn_le_of_inv_mem_of_root_mem hR hRO hHR (fun c hc => ⟨Foliation.Curves.LocalToGlobal.generatingSet_subset_henselizationIn _ _ _ hc, hC c hc⟩) ?_ ?_
    · intro h hh hP
      have hn : ‖S.residueEval h‖ = 1 := le_antisymm (hBn _ hh.2) (not_lt.1 hP)
      have h0 : h ≠ 0 := by
        rintro rfl; rw [ev_zero hS, norm_zero] at hn; exact zero_ne_one hn
      have hinvR : h⁻¹ ∈ Foliation.Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C := Foliation.Curves.LocalToGlobal.inv_mem_of_not_mem_of_isHenselianLocalAt hR hh.1 hP
      refine ⟨hinvR, ?_⟩
      have e : S.residueEval h * S.residueEval h⁻¹ = 1 := by
        rw [← hS.residueEval_mul _ (hRO hh.1) _ (hRO hinvR), mul_inv_cancel₀ h0, ev_one hS]
      rw [eq_inv_of_mul_eq_one_right e]
      exact hB.1.2 _ hh.2 hn
    · intro f hf a0 a ha hd0 hda haa0
      refine ⟨a.2, ?_⟩
      set ι : H →+* Foliation.Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C := (Subalgebra.inclusion hHR).toRingHom with hι
      set evR := Foliation.Curves.LocalToGlobal.residueEvalRingHom hS (Foliation.Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C) hRO with hevR
      let evHB : H →+* B :=
        { toFun := fun x => ⟨S.residueEval x, x.2.2⟩
          map_one' := Subtype.ext (ev_one hS)
          map_mul' := fun x y => Subtype.ext (hS.residueEval_mul _ (hRO x.2.1) _ (hRO y.2.1))
          map_zero' := Subtype.ext (ev_zero hS)
          map_add' := fun x y => Subtype.ext (hS.residueEval_add _ (hRO x.2.1) _ (hRO y.2.1)) }
      set FB : Polynomial B := f.map evHB with hFB
      set F : Polynomial Ω := FB.map (algebraMap B Ω) with hF
      have hcomp : evR.comp ι = (algebraMap B Ω).comp evHB := RingHom.ext fun _ => rfl
      have hFeq : (f.map ι).map evR = F := by rw [map_map, hcomp, hF, hFB, map_map]
      have hFcoef : ∀ i, ‖F.coeff i‖ ≤ 1 := fun i => by
        rw [hF, coeff_map]; exact hBn _ (FB.coeff i).2
      have haO : (a : E) ∈ S.strictHenselization := hRO a.2
      have ha0O : (a0 : E) ∈ S.strictHenselization := hRO a0.2.1
      have hdist : ‖S.residueEval a - S.residueEval a0‖ < 1 := by
        have := haa0
        simp only [StrictHenselianSetting.positiveValuationSet, Set.mem_ofPred_eq] at this
        rwa [ev_sub hS haO ha0O] at this
      have ha0n : ‖S.residueEval a0‖ ≤ 1 := hBn _ a0.2.2
      have han : ‖S.residueEval a‖ ≤ 1 := by
        have : S.residueEval a = (S.residueEval a - S.residueEval a0) + S.residueEval a0 := by ring
        rw [this]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hdist.le ha0n)
      have hFa : F.eval (S.residueEval a) = 0 := by
        rw [← hFeq, show S.residueEval a = evR a from rfl, eval_map, eval₂_hom, ha.eq_zero, _root_.map_zero]
      have hFd : F.derivative.eval (S.residueEval a) =
          S.residueEval (((f.map ι).derivative.eval a : Foliation.Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C) : E) := by
        rw [← hFeq, derivative_map, show S.residueEval a = evR a from rfl, eval_map, eval₂_hom]; rfl
      have hFdn : ‖F.derivative.eval (S.residueEval a)‖ = 1 := by
        refine le_antisymm (Foliation.Curves.LocalToGlobal.norm_eval_le_one_of_norm_coeff_le_one_of_norm_le_one _ (Foliation.Curves.LocalToGlobal.norm_coeff_derivative_le_one F hFcoef) han) ?_
        rw [hFd]
        exact not_lt.1 hda
      have hFd0 : F.derivative.eval (S.residueEval a0) = S.residueEval ((f.derivative.eval a0 : H) : E) := by
        have e1 : F.derivative = f.derivative.map ((algebraMap B Ω).comp evHB) := by
          rw [hF, hFB, derivative_map, derivative_map, map_map]
        rw [e1, show S.residueEval (a0 : E) = ((algebraMap B Ω).comp evHB) a0 from rfl, eval_map, eval₂_hom]
        rfl
      have hFd0n : ‖F.derivative.eval (S.residueEval a0)‖ = 1 := by
        refine le_antisymm (Foliation.Curves.LocalToGlobal.norm_eval_le_one_of_norm_coeff_le_one_of_norm_le_one _ (Foliation.Curves.LocalToGlobal.norm_coeff_derivative_le_one F hFcoef) ha0n) ?_
        rw [hFd0]
        exact not_lt.1 hd0

      set c0 : B := evHB a0 with hc0
      have hc0v : (c0 : Ω) = S.residueEval a0 := rfl
      set gB : Polynomial B := FB.comp (X + Polynomial.C c0) with hgB
      set g : Polynomial Ω := gB.map (algebraMap B Ω) with hg
      have hgF : g = F.comp (X + Polynomial.C (S.residueEval a0)) := by
        rw [hg, hgB, map_comp, hF]
        congr 1
        rw [Polynomial.map_add, map_X, map_C]
        rfl
      have hgm : g.Monic := by
        rw [hg, hgB]
        refine Monic.map _ (Monic.comp (hf.map evHB) (monic_X_add_C c0) ?_)
        rw [natDegree_X_add_C]; exact one_ne_zero
      have hgc : ∀ i, g.coeff i ∈ B := fun i => by rw [hg, coeff_map]; exact (gB.coeff i).2
      have hg0 : ‖g.coeff 0‖ < 1 := by
        rw [coeff_zero_eq_eval_zero, hgF, eval_comp, eval_add, eval_X, eval_C, zero_add]
        have h1 := Foliation.Curves.LocalToGlobal.norm_eval_sub_eval_le_of_norm_coeff_le_one F hFcoef ha0n han
        rw [hFa, sub_zero] at h1
        calc ‖F.eval (S.residueEval a0)‖ ≤ ‖S.residueEval a0 - S.residueEval a‖ := h1
          _ = ‖S.residueEval a - S.residueEval a0‖ := norm_sub_rev _ _
          _ < 1 := hdist
      have hg1 : ‖g.coeff 1‖ = 1 := by
        have e2 : g.coeff 1 = g.derivative.eval 0 := by
          rw [← coeff_zero_eq_eval_zero, coeff_derivative]; simp
        rw [e2, hgF, derivative_comp, derivative_add, derivative_X, derivative_C, add_zero, one_mul,
          eval_comp, eval_add, eval_X, eval_C, zero_add]
        exact hFd0n
      obtain ⟨η, hηB, hηr, hηn⟩ := hB.2 g hgm hgc hg0 hg1
      have hz : F.eval (η + S.residueEval a0) = 0 := by
        have := hηr.eq_zero
        rwa [hgF, eval_comp, eval_add, eval_X, eval_C] at this
      have hzn : ‖η + S.residueEval a0‖ ≤ 1 :=
        (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hηn.le ha0n)
      have hzd : ‖η + S.residueEval a0 - S.residueEval a‖ < 1 := by
        have : η + S.residueEval a0 - S.residueEval a = η + -(S.residueEval a - S.residueEval a0) := by ring
        rw [this]
        refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hηn ?_)
        rw [norm_neg]; exact hdist
      have heq := Foliation.Curves.LocalToGlobal.eq_of_eval_eq_zero_of_norm_derivative_eq_one F hFcoef han hzn hzd hFa hz hFdn
      rw [← heq]
      exact B.add_mem hηB a0.2.2
  exact fun h hh => (hle hh).2

theorem residueEval_mem_normLtOneInSubalgebra {B : Subalgebra k Ω} {R : Subalgebra k E} (hR : IsHenselianLocalAt R S.positiveValuationSet)
    (hmem : ∀ h ∈ R, S.residueEval h ∈ B) (a : R) (ha : a ∈ S.positiveValuationIdeal R) : S.residueEval a ∈ normLtOneInSubalgebra B := by
  obtain ⟨inst, hm⟩ := hR
  have : IsLocalRing R := inst.toIsLocalRing
  have hle : S.positiveValuationIdeal R ≤ IsLocalRing.maximalIdeal R := Ideal.span_le.2 fun x hx => (hm x).2 hx
  exact ⟨hmem a a.2, (hm a).1 (hle ha)⟩

theorem residueEval_mem_idealSpanNormLtOneSq (hS : S.IsStandard) {B : Subalgebra k Ω} {R : Subalgebra k E} (hRO : R ≤ S.strictHenselization)
    (hmem : ∀ h ∈ R, S.residueEval h ∈ B) {z : E} (hz : z ∈ S.maxIdealSqSet R) : S.residueEval z ∈ idealSpanNormLtOneSq B := by
  obtain ⟨a, rfl, ha⟩ := hz
  let φ : R →+* B := (Foliation.Curves.LocalToGlobal.residueEvalRingHom hS R hRO).codRestrict B (fun x => hmem x x.2)
  have hmap : Ideal.map φ (S.positiveValuationIdeal R) ≤ idealSpanNormLtOne B :=
    Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 fun x hx => Ideal.subset_span hx)
  have h1 : φ a ∈ Ideal.map φ (S.positiveValuationIdeal R ^ 2) := Ideal.mem_map_of_mem φ ha
  rw [Ideal.map_pow, pow_two] at h1
  have h2 : φ a ∈ idealSpanNormLtOne B ^ 2 := by
    rw [pow_two]; exact Ideal.mul_mono hmap hmap h1
  exact ⟨φ a, rfl, h2⟩

end Ev

end Foliation.Curves.LocalToGlobal

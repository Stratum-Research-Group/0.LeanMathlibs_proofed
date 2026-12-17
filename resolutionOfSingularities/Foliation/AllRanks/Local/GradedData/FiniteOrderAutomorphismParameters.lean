import Foliation.AllRanks.Local.GradedData.RationalChartStatements
import Foliation.Curves.Local.Uniformization.InertiaRootsOfUnity

universe u

namespace Foliation.AllRanks.Local.GradedData

open IsLocalRing

theorem isNonunitIn_iff_mem_maximalIdeal {k E : Type*} [Field k] [Field E] [Algebra k E] (S : Subalgebra k E) [IsLocalRing S]
    (x : S) : Statement.CompleteModels.IsNonunitIn ((S : Subalgebra k E) : Set E) (x : E) ↔ x ∈ maximalIdeal S := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  unfold Statement.CompleteModels.IsNonunitIn
  constructor
  · rintro (h0 | hinv) ⟨u, hu⟩
    · have h1 := congrArg Subtype.val u.mul_inv
      rw [hu] at h1
      simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at h1
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    · apply hinv
      have h1 := congrArg Subtype.val u.mul_inv
      rw [hu] at h1
      simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at h1
      have hx0 : (x : E) ≠ 0 := by rintro h; rw [h, zero_mul] at h1; exact zero_ne_one h1
      have : ((u⁻¹ : Sˣ) : S).1 = (x : E)⁻¹ := eq_inv_of_mul_eq_one_right h1
      rw [← this]; exact ((u⁻¹ : Sˣ) : S).2
  · intro h
    by_contra hc
    push Not at hc
    apply h
    refine ⟨⟨x, ⟨(x : E)⁻¹, hc.2⟩, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
    · simp [mul_inv_cancel₀ hc.1]
    · simp [inv_mul_cancel₀ hc.1]

theorem finiteOrderAutomorphismParameters : FiniteOrderInertiaFixingParametersTrivial.{u} := by
  intro k E _ _ _ _ S Kt N z Fix hreg hSK hfrac hz hspan σ hfin hinert hfix hmove
  obtain ⟨n, hn, hσn⟩ := hfin
  have hσS : ∀ x (hx : x ∈ S), ((σ ⟨x, hSK hx⟩ : Kt) : E) ∈ S := fun x hx => (hinert ⟨x, hSK hx⟩ hx).1
  have hpowS : ∀ j : ℕ, ∀ x (hx : x ∈ S), (((σ ^ j) ⟨x, hSK hx⟩ : Kt) : E) ∈ S := by
    intro j
    induction j with
    | zero => intro x hx; simpa using hx
    | succ j ih =>
      intro x hx
      rw [pow_succ', AlgEquiv.mul_apply]
      have h1 := ih x hx
      have := hσS _ h1
      simpa using this
  have hsymm : ∀ y : Kt, σ.symm y = (σ ^ (n - 1)) y := by
    intro y
    have h1 : σ * σ ^ (n - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel hn, hσn]
    have h2 : σ ^ (n - 1) = σ⁻¹ := eq_inv_of_mul_eq_one_right h1
    rw [h2]; rfl
  have hsymmS : ∀ x (hx : x ∈ S), ((σ.symm ⟨x, hSK hx⟩ : Kt) : E) ∈ S := fun x hx => by
    rw [hsymm]; exact hpowS _ x hx
  let f : S ≃+* S :=
    { toFun := fun x => ⟨((σ ⟨x, hSK x.2⟩ : Kt) : E), hσS x x.2⟩
      invFun := fun x => ⟨((σ.symm ⟨x, hSK x.2⟩ : Kt) : E), hsymmS x x.2⟩
      left_inv := fun x => by ext; simp
      right_inv := fun x => by ext; simp
      map_mul' := fun x y => by
        ext
        show ((σ ⟨(x : E) * y, hSK (x * y).2⟩ : Kt) : E) = ((σ ⟨x, hSK x.2⟩ : Kt) : E) * ((σ ⟨y, hSK y.2⟩ : Kt) : E)
        rw [show (⟨(x : E) * y, hSK (x * y).2⟩ : Kt) = ⟨x, hSK x.2⟩ * ⟨y, hSK y.2⟩ from rfl, map_mul]; rfl
      map_add' := fun x y => by
        ext
        show ((σ ⟨(x : E) + y, hSK (x + y).2⟩ : Kt) : E) = ((σ ⟨x, hSK x.2⟩ : Kt) : E) + ((σ ⟨y, hSK y.2⟩ : Kt) : E)
        rw [show (⟨(x : E) + y, hSK (x + y).2⟩ : Kt) = ⟨x, hSK x.2⟩ + ⟨y, hSK y.2⟩ from rfl, map_add]; rfl }
  have hf : ∀ x : S, ((f x : S) : E) = ((σ ⟨x, hSK x.2⟩ : Kt) : E) := fun _ => rfl
  have hfpow : ∀ j : ℕ, ∀ x : S, (((f ^ j) x : S) : E) = (((σ ^ j) ⟨x, hSK x.2⟩ : Kt) : E) := by
    intro j
    induction j with
    | zero => intro x; rfl
    | succ j ih =>
      intro x
      rw [pow_succ', RingAut.mul_apply, hf, pow_succ', AlgEquiv.mul_apply]
      congr 2
      exact Subtype.ext (ih x)
  let _ : Algebra ℚ S := ((algebraMap k S).comp (algebraMap ℚ k)).toAlgebra
  set D : S → S := fun s => f s - s with hD
  have hDmul : ∀ a b : S, D (a * b) = f a * D b + D a * b := by
    intro a b; simp only [hD, map_mul]; ring
  have hDadd : ∀ a b : S, D (a + b) = D a + D b := by
    intro a b; simp only [hD, map_add]; ring
  have hD0 : D 0 = 0 := by simp [hD]
  have hres : ∀ s : S, D s ∈ maximalIdeal S := by
    intro s
    rw [← isNonunitIn_iff_mem_maximalIdeal]
    have := (hinert ⟨s, hSK s.2⟩ s.2).2
    simpa [hD, hf] using this
  set m := maximalIdeal S with hm
  let zS : Fin N → S := fun j => ⟨z j, hz j⟩
  have hmspan : m = Ideal.span (Set.range zS) := by
    ext x
    rw [← isNonunitIn_iff_mem_maximalIdeal, ← hspan x]
    constructor
    · intro h
      refine (Ideal.span_mono ?_) h
      rintro y ⟨j, hj⟩; exact ⟨j, Subtype.ext hj.symm⟩
    · intro h
      refine (Ideal.span_mono ?_) h
      rintro y ⟨j, rfl⟩; exact ⟨j, rfl⟩
  set J : Ideal S := Ideal.span (zS '' (Fix : Set (Fin N))) with hJ
  have hJm : J ≤ m := by
    rw [hmspan]; exact Ideal.span_mono (Set.image_subset_range _ _)
  have hfm : ∀ a ∈ m, f a ∈ m := fun a ha => by
    have : f a = a + D a := by simp [hD]
    rw [this]; exact m.add_mem ha (hres a)

  have hDz : ∀ j, D (zS j) ∈ J := by
    intro j
    by_cases hj : j ∈ Fix
    · have : D (zS j) = 0 := by
        ext; simp only [hD, AddSubgroupClass.coe_sub, hf]; rw [hfix j hj (hSK (hz j))]; simp [zS]
      rw [this]; exact J.zero_mem
    · obtain ⟨c, hc, hce⟩ := hmove j hj (hSK (hz j))
      have : D (zS j) = ∑ i, if i ∈ Fix then (⟨c i, hc i⟩ : S) * zS i else 0 := by
        ext
        simp only [hD, AddSubgroupClass.coe_sub, hf]
        rw [show ((⟨((zS j : S) : E), hSK (zS j).2⟩ : Kt)) = ⟨z j, hSK (hz j)⟩ from rfl, hce]
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp [zS]
      rw [this]
      refine J.sum_mem fun i _ => ?_
      split_ifs with hi
      · exact J.mul_mem_left _ (Ideal.subset_span ⟨i, hi, rfl⟩)
      · exact J.zero_mem

  have hA : ∀ x ∈ m, D x ∈ m ^ 2 ⊔ J := by
    intro x hx
    rw [hmspan] at hx
    induction hx using Submodule.span_induction with
    | mem y hy => obtain ⟨j, rfl⟩ := hy; exact Ideal.mem_sup_right (hDz j)
    | zero => rw [hD0]; exact (m ^ 2 ⊔ J).zero_mem
    | add a b _ _ ha hb => rw [hDadd]; exact (m ^ 2 ⊔ J).add_mem ha hb
    | smul a b hb ih =>
      rw [smul_eq_mul, hDmul]
      refine (m ^ 2 ⊔ J).add_mem ((m ^ 2 ⊔ J).mul_mem_left _ ih) (Ideal.mem_sup_left ?_)
      rw [pow_two]
      refine Ideal.mul_mem_mul (hres a) ?_
      rw [hmspan]; exact hb

  have hB2 : ∀ y ∈ m ^ 2, D y ∈ m ^ 2 := by
    intro y hy
    rw [pow_two] at hy ⊢
    refine Submodule.mul_induction_on (C := fun y => D y ∈ m * m) hy ?_ ?_
    · intro a ha b hb
      rw [hDmul]
      exact (m * m).add_mem (Ideal.mul_mem_mul (hfm a ha) (hres b)) (Ideal.mul_mem_mul (hres a) hb)
    · intro a b ha hb; rw [hDadd]; exact (m * m).add_mem ha hb
  have hBJ : ∀ y ∈ J, D y ∈ m ^ 2 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, hi, rfl⟩ := hy
      have : D (zS i) = 0 := by
        ext; simp only [hD, AddSubgroupClass.coe_sub, hf]; rw [hfix i hi (hSK (hz i))]; simp [zS]
      rw [this]; exact (m ^ 2).zero_mem
    | zero => rw [hD0]; exact (m ^ 2).zero_mem
    | add a b _ _ ha hb => rw [hDadd]; exact (m ^ 2).add_mem ha hb
    | smul a b hb ih =>
      rw [smul_eq_mul, hDmul]
      refine (m ^ 2).add_mem ((m ^ 2).mul_mem_left _ ih) ?_
      rw [pow_two]; exact Ideal.mul_mem_mul (hres a) (hJm hb)
  have hB : ∀ y ∈ m ^ 2 ⊔ J, D y ∈ m ^ 2 := by
    intro y hy
    obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.1 hy
    rw [hDadd]; exact (m ^ 2).add_mem (hB2 y1 hy1) (hBJ y2 hy2)
  have hfn : f ^ n = 1 := by
    ext x
    rw [hfpow, hσn]
    rfl
  have hf1 : f = 1 := Curves.Local.Uniformization.eq_one_of_finiteOrder_of_unipotent_cotangent f hn hfn hres ⟨2, fun x hx => by
    show D (D x) ∈ m ^ 2
    exact hB _ (hA x hx)⟩

  ext x
  obtain ⟨a, ha, b, hb, hb0, hx⟩ := hfrac x x.2
  have hfa : ((σ ⟨a, hSK ha⟩ : Kt) : E) = a := by
    have := congrArg (fun g : S ≃+* S => ((g ⟨a, ha⟩ : S) : E)) hf1
    simpa [hf] using this
  have hfb : ((σ ⟨b, hSK hb⟩ : Kt) : E) = b := by
    have := congrArg (fun g : S ≃+* S => ((g ⟨b, hb⟩ : S) : E)) hf1
    simpa [hf] using this
  have hxe : x = (⟨a, hSK ha⟩ : Kt) / ⟨b, hSK hb⟩ := Subtype.ext (by rw [hx]; rfl)
  rw [hxe, map_div₀]
  simp only [IntermediateField.coe_div, hfa, hfb, AlgEquiv.one_apply]

end Foliation.AllRanks.Local.GradedData

import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.HomogeneousComponents
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationInvariant
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ} {G : TorusGrading k K j}

theorem exists_sum_piece_of_mem {A : Subalgebra k K} (hA : G.IsHomogeneous A) {x : K} (hx : x ∈ A) :
    ∃ (s : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → K), (∀ l, c l ∈ G.pc l ∧ c l ∈ A) ∧ x = ∑ l ∈ s, c l := by
  have h1 := hA (show x ∈ Subalgebra.toSubmodule A from hx)
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 h1
  exact ⟨f.support, f, fun l => ⟨(hf l).1, (hf l).2⟩, rfl⟩

theorem fieldTwist_sum (t : Fin j → kˣ) (s : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → K) (hc : ∀ l, c l ∈ G.pc l) :
    fieldTwist G t (∑ l ∈ s, c l) = ∑ l ∈ s, character l t • c l := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ => fieldTwist_of_mem_piece G t (hc l)

theorem fieldTwist_mem_of_isHomogeneous {A : Subalgebra k K} (hA : G.IsHomogeneous A) (t : Fin j → kˣ) {a : K} (ha : a ∈ A) : fieldTwist G t a ∈ A := by
  obtain ⟨s, c, hc, rfl⟩ := exists_sum_piece_of_mem hA ha
  rw [fieldTwist_sum t s c fun l => (hc l).1]
  exact Subalgebra.sum_mem _ fun l _ => A.smul_mem (hc l).2 _

theorem isIntegral_fieldTwist {A : Subalgebra k K} (hA : G.IsHomogeneous A) (t : Fin j → kˣ) {x : K} (hx : IsIntegral A x) :
    IsIntegral A (fieldTwist G t x) :=
  IsIntegral.map_of_comp_eq ((fieldTwist G t).restrict A A fun _ ha => fieldTwist_mem_of_isHomogeneous hA t ha) (fieldTwist G t)
    (RingHom.ext fun _ => rfl) hx

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationInvariant

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationInvariant
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension DirectSum
universe u

theorem normalizationInvariant_of_infinite_units {k : Type u} [CommRing k] [IsDomain k] [IsNoetherianRing k] [Infinite kˣ] (hN : NormalizationFinite k) : NormalizationInvariant k := by
  classical
  intro K _ _ _ j G A hA hfg hfrac
  have memN : ∀ {x : K}, x ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A ↔ IsIntegral A x := mem_normalization_iff
  obtain ⟨_, T, hT, hNormEqSpan⟩ := hN hfg hfrac
  choose a ha b hb hb0 hab using hfrac
  set d : K := ∏ t ∈ hT.toFinset, b t with hd_def
  have hdA : d ∈ A := Subalgebra.prod_mem _ fun t _ => hb t
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.2 fun t _ => hb0 t
  have hdT : ∀ t ∈ T, d * t ∈ A := by
    intro t ht
    have ht' : t ∈ hT.toFinset := hT.mem_toFinset.2 ht
    rw [hd_def, ← Finset.prod_erase_mul _ _ ht', mul_assoc]
    have : b t * t = a t := by rw [mul_comm]; exact (eq_div_iff (hb0 t)).1 (hab t)
    rw [this]
    exact A.mul_mem (Subalgebra.prod_mem _ fun t' _ => hb t') (ha t)
  have hdN : ∀ y ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A, d * y ∈ A := by
    intro y hy
    have hy' : y ∈ Submodule.span A T := by
      have : y ∈ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A : Set K) := hy
      rw [hNormEqSpan] at this
      exact this
    clear hy
    induction hy' using Submodule.span_induction with
    | mem x hx => exact hdT x hx
    | zero => rw [mul_zero]; exact A.zero_mem
    | add x y _ _ h1 h2 => rw [mul_add]; exact A.add_mem h1 h2
    | smul r x _ h1 =>
      rw [Algebra.smul_def, mul_left_comm]
      exact A.mul_mem r.2 h1
  let W : Submodule k K :=
    { carrier := {c | c ∈ A ∧ ∀ y ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A, c * y ∈ A}
      add_mem' := fun {c c'} hc hc' => ⟨A.add_mem hc.1 hc'.1, fun y hy => by
        rw [add_mul]; exact A.add_mem (hc.2 y hy) (hc'.2 y hy)⟩
      zero_mem' := ⟨A.zero_mem, fun y _ => by rw [zero_mul]; exact A.zero_mem⟩
      smul_mem' := fun r c hc => ⟨A.smul_mem hc.1 r, fun y hy => by
        rw [smul_mul_assoc]; exact A.smul_mem (hc.2 y hy) r⟩ }
  obtain ⟨s, c, hc, hds⟩ := exists_sum_piece_of_mem hA hdA
  have htw : ∀ t : Fin j → kˣ, ∑ l ∈ s, character l t • c l ∈ W := by
    intro t
    rw [← fieldTwist_sum t s c fun l => (hc l).1, ← hds]
    change fieldTwist G t d ∈ A ∧ ∀ y ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A, fieldTwist G t d * y ∈ A
    refine ⟨fieldTwist_mem_of_isHomogeneous hA t hdA, fun y hy => ?_⟩
    rw [← fieldTwist_fieldTwist_inv G t y, ← map_mul]
    exact fieldTwist_mem_of_isHomogeneous hA t (hdN _ (memN.2 (isIntegral_fieldTwist hA t⁻¹ (memN.1 hy))))
  obtain ⟨m, hms, hm0⟩ : ∃ m ∈ s, c m ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [← hds]; exact hd0)
  obtain ⟨δ, hδ, hδW⟩ := exists_smul_mem_of_sum_character_smul_mem W s c htw m hms
  set h : K := δ • c m with hh
  have hpc : h ∈ G.pc m := (G.pc m).smul_mem δ (hc m).1
  have hhA : h ∈ A := hδW.1
  have hhN : ∀ y ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A, h * y ∈ A := hδW.2
  have h0 : h ≠ 0 := by
    rw [hh, Algebra.smul_def]
    exact mul_ne_zero ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective k K)).2 hδ) hm0
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hfg
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hle : (⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A) ≤ ⨆ l, G.pc l := iSup_mono fun l => inf_le_left
  have hAS : ∀ {z : K}, z ∈ A → ∃ r : HomogeneousDirectSum G, coeRingHom G r = z := fun hz =>
    exists_coeRingHom_eq_of_mem_iSup G (hle (hA (show _ ∈ Subalgebra.toSubmodule A from hz)))
  have key : ∀ x ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A, ∀ r : HomogeneousDirectSum G, coeRingHom G r = h * x → ∀ L,
      (∀ a ∈ r.support, toLex a ≤ toLex L) → ((r L : G.pc L) : K) * h⁻¹ ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A := by
    intro x hx r hr L hL
    refine memN.2 (IsAlmostIntegral.isIntegral ⟨⟨h, hhA⟩, mem_nonZeroDivisors_of_ne_zero ?_, fun n => ?_⟩)
    · intro e
      exact h0 (congrArg Subtype.val e)
    · have hxn : h * x ^ n ∈ A := hhN _ (pow_mem hx n)
      obtain ⟨rn, hrn⟩ := hAS hxn
      have e1 : (of (fun l => G.pc l) m ⟨h, hpc⟩) ^ n * rn = (of (fun l => G.pc l) m ⟨h, hpc⟩) * r ^ n := by
        apply coeRingHom_injective G
        rw [map_mul, map_mul, map_pow, map_pow, hrn, hr, coeRingHom_of]
        ring
      have e2 := pow_mul_apply_nsmul_add G ⟨h, hpc⟩ rn (m + n • L - n • m) n
      rw [e1] at e2
      have eb : n • m + (m + n • L - n • m) = m + n • L := by abel
      rw [eb, DirectSum.coe_of_mul_apply_add, (pow_apply_nsmul_of_forall_toLex_le G r L hL n).2] at e2
      have hbA := component_mem_of_isHomogeneous G hA rn (by rw [hrn]; exact hxn) (m + n • L - n • m)
      refine ⟨⟨_, hbA⟩, ?_⟩
      change (((rn (m + n • L - n • m)) : G.pc _) : K) = h * (((r L : G.pc L) : K) * h⁻¹) ^ n
      have hpn : (h : K) ^ n ≠ 0 := pow_ne_zero n h0
      rw [mul_pow, inv_pow]
      apply mul_left_cancel₀ hpn
      rw [← e2]
      field_simp
  have main : ∀ n : ℕ, ∀ x ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A, ∀ r : HomogeneousDirectSum G, coeRingHom G r = h * x → r.support.card ≤ n →
      ∀ a, ((r a : G.pc a) : K) * h⁻¹ ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A := by
    intro n
    induction n with
    | zero =>
      intro x hx r hr hcard a
      rw [DFinsupp.support_eq_empty.1 (Finset.card_eq_zero.1 (Nat.le_zero.1 hcard))]
      simp only [DirectSum.zero_apply, ZeroMemClass.coe_zero, zero_mul]
      exact Subalgebra.zero_mem _
    | succ n ih =>
      intro x hx r hr hcard a
      by_cases hr0 : r.support = ∅
      · rw [DFinsupp.support_eq_empty.1 hr0]
        simp only [DirectSum.zero_apply, ZeroMemClass.coe_zero, zero_mul]
        exact Subalgebra.zero_mem _
      obtain ⟨L, hLs, hL⟩ := Finset.exists_max_image r.support toLex (Finset.nonempty_iff_ne_empty.2 hr0)
      have hy := key x hx r hr L hL
      by_cases haL : a = L
      · subst haL
        exact hy
      set r' : HomogeneousDirectSum G := r - of (fun l => G.pc l) L (r L) with hr'def
      have hval : ∀ b, b ≠ L → r' b = r b := by
        intro b hb
        rw [hr'def, DirectSum.sub_apply, DirectSum.of_eq_of_ne L b _ hb, sub_zero]
      have hvalL : r' L = 0 := by
        rw [hr'def, DirectSum.sub_apply, DirectSum.of_eq_same, sub_self]
      have hr' : coeRingHom G r' = h * (x - ((r L : G.pc L) : K) * h⁻¹) := by
        rw [hr'def, map_sub, coeRingHom_of, hr, mul_sub, mul_comm h (_ * h⁻¹), mul_assoc, inv_mul_cancel₀ h0, mul_one]
      have hsupp : r'.support ⊆ r.support.erase L := by
        intro b hb
        rw [Finset.mem_erase]
        have hb' := DFinsupp.mem_support_iff.1 hb
        have hbL : b ≠ L := fun e => hb' (by rw [e]; exact hvalL)
        refine ⟨hbL, DFinsupp.mem_support_iff.2 ?_⟩
        rw [← hval b hbL]
        exact hb'
      have hcard' : r'.support.card ≤ n := by
        have := Finset.card_le_card hsupp
        rw [Finset.card_erase_of_mem hLs] at this
        omega
      have := ih _ (Subalgebra.sub_mem _ hx hy) r' hr' hcard' a
      rwa [hval a haL] at this
  unfold TorusGrading.IsHomogeneous
  intro x hx
  have hxN : x ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A := hx
  obtain ⟨r, hr⟩ := hAS (hhN x hxN)
  have hxsum : x = ∑ a ∈ r.support, ((r a : G.pc a) : K) * h⁻¹ := by
    rw [← Finset.sum_mul, ← coeRingHom_apply_eq_sum G r, hr, mul_comm h x, mul_assoc, mul_inv_cancel₀ h0, mul_one]
  rw [hxsum]
  exact Submodule.sum_mem _ fun a _ =>
    Submodule.mem_iSup_of_mem (a + -m) ⟨G.mul _ _ _ _ (r a).2 (G.inv m _ hpc), main _ x hxN r hr le_rfl a⟩

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationInvariant

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe v
theorem normalizationInvariant_of_isDiscreteValuationRing (k : Type v) [CommRing k] [IsDomain k] [IsDiscreteValuationRing k] [CharZero k]
    (hN : NormalizationFinite k) : NormalizationInvariant k := by
  exact @Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationInvariant.normalizationInvariant_of_infinite_units k _ _ _ (@Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationInvariant.infinite_units_of_isDiscreteValuationRing k _ _ _ _) hN
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

import Foliation.AllRanks.Global.LocalGoodness.ListedPieceBasics

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem div_mem_of_spanIn_eq {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {x y : K} (hy : y ≠ 0)
    (h : spanIn R {x} = spanIn R {y}) : x / y ∈ R := by
  have hx : x ∈ spanIn R {y} := by rw [← h]; exact Submodule.subset_span rfl
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hx
  have hr' : (r : K) * y = x := hr
  rw [← hr', mul_div_assoc, div_self hy, mul_one]
  exact r.2

theorem rootOfUnity_mem_range [IsAlgClosed k] {ζ : E} {N : ℕ} (hN : 0 < N) (hζ : ζ ^ N = 1) :
    ζ ∈ (algebraMap k E).range := by
  have hint : IsIntegral k ζ := IsIntegral.of_pow hN (by rw [hζ]; exact isIntegral_one)
  exact minpoly.mem_range_of_degree_eq_one k ζ
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hint))

theorem kummerField_le_of_dominatingEquations (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K)
    (π : IdealSheaf k K) : KummerFieldLEOfDomination K F X π := by
  intro hS ff V La La' hL hL' A h h' htr htr' M c hM hspan hdiv
  have : IsAlgClosed k := hS.1
  have : CharZero k := hS.2.1
  have : IsAlgClosed E := hS.2.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hh : ∀ a, h a ≠ 0 := fun a => (htr.2.2 a).1
  have hh' : ∀ b, h' b ≠ 0 := fun b => (htr'.2.2 b).1
  have hP : ∀ a, (∏ b, h' b ^ c a b) ≠ 0 := fun a =>
    Finset.prod_ne_zero_iff.2 (fun b _ => zpow_ne_zero _ (hh' b))
  set u : Fin La.length → K := fun a => h a ^ M a / ∏ b, h' b ^ c a b with hu_def
  have hu0 : ∀ a, u a ≠ 0 := fun a => div_ne_zero (pow_ne_zero _ (hh a)) (hP a)
  have huA : ∀ a, u a ∈ A := fun a => (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).mem_local.2 (fun R hR =>
    div_mem_of_spanIn_eq (hP a) (hspan a R hR))
  have huiA : ∀ a, (u a)⁻¹ ∈ A := fun a => (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).mem_local.2 (fun R hR => by
    rw [hu_def, inv_div]
    exact div_mem_of_spanIn_eq (pow_ne_zero _ (hh a)) (hspan a R hR).symm)
  refine ⟨u, fun a => ⟨huA a, hu0 a, huiA a, (div_mul_cancel₀ _ (hP a)).symm⟩, ?_⟩

  set Kf' := KummerCharts.kummerExtension K (toEFamily ff.equations) ff.rootDegree (toEFamily (Fin.append h' u)) (Fin.append La'.order (fun a => La.order a * M a))
    with hKf'
  have memK : ∀ x ∈ K, x ∈ Kf' := fun x hx => Kf'.algebraMap_mem ⟨x, hx⟩
  have key : ∀ a (x : E), x ^ La.order a = toEFamily h a → x ∈ Kf' := by
    intro a x hx
    have he' : ∀ b, 0 < La'.order b := fun b => (hL'.2 b).2.2
    have he : 0 < La.order a := (hL.2 a).2.2
    set N := La.order a * M a with hN
    have hNpos : 0 < N := Nat.mul_pos he (hM a)
    choose y hy using fun b => IsAlgClosed.exists_pow_nat_eq (((h' b : K) : E)) (he' b)
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (((u a : K) : E)) hNpos
    have hyK : ∀ b, y b ∈ Kf' := fun b => KummerCharts.equationRoot_mem_kummerExtension K _ _ _ _ (Fin.castAdd La.length b)
      (by simp only [Fin.append_left, toEFamily]; exact hy b)
    have hwK : w ∈ Kf' := KummerCharts.equationRoot_mem_kummerExtension K _ _ _ _ (Fin.natAdd La'.length a)
      (by simp only [Fin.append_right, toEFamily]; exact hw)
    choose kk hkk using fun b => hdiv a b
    set z : E := w * ∏ b, y b ^ kk b with hz
    have hzK : z ∈ Kf' := Kf'.mul_mem hwK (prod_mem (fun b _ => zpow_mem (hyK b) _))
    have hy0 : ∀ b, y b ≠ 0 := fun b h0 => by
      have := hy b; rw [h0, zero_pow (he' b).ne'] at this
      exact hh' b (by exact_mod_cast this.symm)
    have hyb : ∀ b, (y b ^ kk b) ^ N = ((h' b : K) : E) ^ c a b := by
      intro b
      rw [← zpow_natCast, ← zpow_mul]
      have e1 : kk b * (N : ℤ) = (La'.order b : ℤ) * c a b := by
        have := hkk b; push_cast [hN] at this ⊢; linarith
      rw [e1, zpow_mul, zpow_natCast, hy b]
    have hzN : z ^ N = ((h a : K) : E) ^ M a := by
      rw [hz, mul_pow, ← Finset.prod_pow, hw]
      simp only [hyb]
      have e2 : h a ^ M a = u a * ∏ b, h' b ^ c a b := (div_mul_cancel₀ _ (hP a)).symm
      have e3 := congrArg (fun t : K => (t : E)) e2
      simp only [IntermediateField.coe_mul, IntermediateField.coe_pow] at e3
      rw [e3]
      congr 1
      symm
      rw [show ((∏ b, h' b ^ c a b : K) : E) = K.val (∏ b, h' b ^ c a b) from rfl, map_prod]
      refine Finset.prod_congr rfl (fun b _ => ?_)
      rw [map_zpow₀]
      rfl
    have hxN : x ^ N = ((h a : K) : E) ^ M a := by rw [hN, pow_mul, hx]; rfl
    have hha : ((h a : K) : E) ≠ 0 := fun h0 => hh a (by exact_mod_cast h0)
    have hz0 : z ≠ 0 := fun h0 => by
      rw [h0, zero_pow hNpos.ne'] at hzN; exact pow_ne_zero _ hha hzN.symm
    have hζ : (x / z) ^ N = 1 := by rw [div_pow, hxN, ← hzN, div_self (pow_ne_zero _ hz0)]
    obtain ⟨c0, hc0⟩ := rootOfUnity_mem_range (k := k) hNpos hζ
    have hζK : x / z ∈ Kf' := by rw [← hc0]; exact memK _ (K.algebraMap_mem c0)
    have : x = (x / z) * z := (div_mul_cancel₀ x hz0).symm
    rw [this]
    exact Kf'.mul_mem hζK hzK
  have hsub : KummerCharts.kummerExtension K (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order ≤ Kf' := by
    rw [KummerCharts.kummerExtension, IntermediateField.adjoin_le_iff]
    rintro x (⟨i, hi⟩ | ⟨a, ha⟩)
    · exact KummerCharts.frameRoot_mem_kummerExtension K _ _ _ _ i hi
    · exact key a x ha
  intro x hx
  exact hsub hx

end Foliation.AllRanks.Global.LocalGoodness

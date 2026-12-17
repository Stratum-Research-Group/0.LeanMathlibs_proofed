import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelSubgroups.ShiftedTruncatedPolynomial
universe u

namespace Desingularization.SemistableReduction.AnalyticFrames.AdditiveSeries

noncomputable section
open MvPolynomial Module Submodule

section
variable {E : Type u} [Field E] (p : ℕ) [Fact p.Prime] [CharP E p] {N : ℕ} (G : AddSubgroup (Fin N → E))

def coordFun : Fin N → (G → E) := fun i g => (g : Fin N → E) i

theorem aeval_pi_apply {X : Type*} {r : ℕ} (w : Fin r → X → E) (Q : MvPolynomial (Fin r) E) (x : X) :
    (aeval (R := E) w Q : X → E) x = MvPolynomial.eval (fun j => w j x) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

theorem aeval_coordFun_apply (f : MvPolynomial (Fin N) E) (g : G) : (aeval (coordFun G) f) g = eval (g : Fin N → E) f := by
  rw [aeval_pi_apply]; rfl

theorem apply_add_of_mem_additiveElements {x : G → E} (hx : x ∈ additiveElements (E := E) p (coordFun G)) (g h : G) : x (g + h) = x g + x h := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨i, n⟩, rfl⟩ := hx
    simp only [Pi.pow_apply, coordFun, AddSubgroup.coe_add, Pi.add_apply]
    exact add_pow_char_pow (R := E) _ _ p n
  | zero => simp
  | add x y _ _ hx hy => simp only [Pi.add_apply, hx, hy]; ring
  | smul c x _ hx => simp only [Pi.smul_apply, hx, smul_add]

theorem apply_zero_of_mem_additiveElements {x : G → E} (hx : x ∈ additiveElements (E := E) p (coordFun G)) : x 0 = 0 := by
  have := apply_add_of_mem_additiveElements p G hx 0 0
  simp only [add_zero] at this
  exact left_eq_add.1 this

def addMonoidHomOfMemAdditiveElements {x : G → E} (hx : x ∈ additiveElements (E := E) p (coordFun G)) (H : AddSubgroup (Fin N → E)) (hH : H ≤ G) :
    H →+ E where
  toFun e := x ⟨e, hH e.2⟩
  map_zero' := by
    have := apply_zero_of_mem_additiveElements p G hx
    exact this
  map_add' a b := by
    have := apply_add_of_mem_additiveElements p G hx ⟨a, hH a.2⟩ ⟨b, hH b.2⟩
    exact this

def zmodLinearCombination (F : Finset G) : (F → ZMod p) →+ (Fin N → E) where
  toFun t := ∑ i : F, ZMod.castHom (dvd_refl p) E (t i) • ((i : G) : Fin N → E)
  map_zero' := by simp
  map_add' a b := by simp only [Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]

theorem zmodLinearCombination_mem (F : Finset G) (t : F → ZMod p) : zmodLinearCombination p G F t ∈ G := by
  refine sum_mem fun i _ => ?_
  rw [ZMod.castHom_apply, ← ZMod.natCast_val, Nat.cast_smul_eq_nsmul]
  exact AddSubgroup.nsmul_mem _ (i : G).2 _

theorem mem_range_zmodLinearCombination (F : Finset G) (g : G) (hg : g ∈ F) :
    (g : Fin N → E) ∈ (zmodLinearCombination p G F).range := by
  classical
  refine ⟨Pi.single ⟨g, hg⟩ 1, ?_⟩
  change ∑ i : F, ZMod.castHom (dvd_refl p) E (Pi.single (M := fun _ : F => ZMod p) ⟨g, hg⟩ 1 i) •
    ((i : G) : Fin N → E) = g
  rw [Finset.sum_eq_single ⟨g, hg⟩ (fun b _ hb => by rw [Pi.single_eq_of_ne hb, map_zero, zero_smul])
    (by simp)]
  simp

def vanishingOnSubgroup (G₁ : AddSubgroup (Fin N → E)) : Submodule E (G → E) where
  carrier := {x | ∀ g : G, (g : Fin N → E) ∈ G₁ → x g = 0}
  add_mem' ha hb g hg := by simp [ha g hg, hb g hg]
  zero_mem' g _ := rfl
  smul_mem' c x hx g hg := by simp [hx g hg]

def restrictToSubgroup (G₁ : AddSubgroup (Fin N → E)) (h1G : G₁ ≤ G) : (G → E) →ₗ[E] (G₁ → E) :=
  LinearMap.pi fun e => (LinearMap.proj (⟨e.1, h1G e.2⟩ : G) : (G → E) →ₗ[E] E)

theorem restrictToSubgroup_apply (G₁ : AddSubgroup (Fin N → E)) (h1G : G₁ ≤ G) (x : G → E) (e : G₁) :
    restrictToSubgroup G G₁ h1G x e = x ⟨e.1, h1G e.2⟩ := rfl

theorem mem_vanishingOnSubgroup_iff (G₁ : AddSubgroup (Fin N → E)) (h1G : G₁ ≤ G) (x : G → E) :
    x ∈ vanishingOnSubgroup G G₁ ↔ restrictToSubgroup G G₁ h1G x = 0 := by
  constructor
  · intro h; funext e; exact h _ e.2
  · intro h g hg; have := congrFun h ⟨g.1, hg⟩; simpa [restrictToSubgroup_apply] using this

include p in
theorem exists_coord_infinite_range_of_infinite (hG : (G : Set (Fin N → E)).Infinite) :
    ∃ i, (Set.range fun g : G => (g : Fin N → E) i).Infinite := by
  by_contra h
  push Not at h
  apply hG
  refine (Set.Finite.pi (t := fun i => Set.range fun g : G => (g : Fin N → E) i) fun i =>
    h i).subset ?_
  intro x hx i _
  exact ⟨⟨x, hx⟩, rfl⟩

theorem exists_ne_zero_mem_vanishingOnSubgroup (hG : (G : Set (Fin N → E)).Infinite) (G₁ : AddSubgroup (Fin N → E))
    (h1G : G₁ ≤ G) (h1 : (G₁ : Set (Fin N → E)).Finite) :
    ∃ y ∈ additiveElements (E := E) p (coordFun G), y ∈ vanishingOnSubgroup G G₁ ∧ y ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ := exists_coord_infinite_range_of_infinite p G hG
  have : Fintype G₁ := h1.fintype
  set K := Fintype.card G₁
  let w : Fin (K + 1) → (G → E) := fun n => coordFun G i ^ p ^ (n : ℕ)
  have hw : LinearIndependent E w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc n
    let Qp : Polynomial E := ∑ n', Polynomial.C (c n') * Polynomial.X ^ p ^ (n' : ℕ)
    have hroot : ∀ g : G, Qp.IsRoot ((g : Fin N → E) i) := by
      intro g
      have := congrFun hc g
      simp only [Finset.sum_apply, Pi.smul_apply, w, Pi.pow_apply, coordFun, smul_eq_mul, Pi.zero_apply] at this
      simp [Qp, Polynomial.eval_finsetSum, this]
    have hQ : Qp = 0 := Polynomial.eq_zero_of_infinite_isRoot Qp
      (hi.mono (by rintro _ ⟨g, rfl⟩; exact hroot g))
    have := congrArg (fun P => Polynomial.coeff P (p ^ (n : ℕ))) hQ
    simp only [Qp, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single n (fun b _ hb => by
      rw [if_neg]; intro h; exact hb (Fin.ext (Nat.pow_right_injective (Fact.out : p.Prime).two_le h).symm))
      (by simp)] at this
    simpa using this
  let S := Submodule.span E (Set.range w)
  have hSA : S ≤ additiveElements (E := E) p (coordFun G) :=
    span_le.2 (by rintro _ ⟨n, rfl⟩; exact subset_span ⟨(i, n), rfl⟩)
  let ρ : S →ₗ[E] (G₁ → E) := (restrictToSubgroup G G₁ h1G).comp S.subtype
  have : FiniteDimensional E S := FiniteDimensional.span_of_finite E (Set.finite_range w)
  have hdim : finrank E (G₁ → E) < finrank E S := by
    rw [Module.finrank_fintype_fun_eq_card, finrank_span_eq_card hw, Fintype.card_fin]
    omega
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := ρ) hdim)
  refine ⟨y.1, hSA y.2, (mem_vanishingOnSubgroup_iff G G₁ h1G _).2 (by have := LinearMap.mem_ker.1 hy; exact this),
    fun h => hy0 (Subtype.ext h)⟩

theorem exists_complement_mod_vanishingOnSubgroup (G₁ : AddSubgroup (Fin N → E)) (h1G : G₁ ≤ G) (h1 : (G₁ : Set (Fin N → E)).Finite) :
    ∃ (r : ℕ) (β : Fin r → (G → E)), (∀ j, β j ∈ additiveElements (E := E) p (coordFun G)) ∧
      additiveElements (E := E) p (coordFun G) ≤ (additiveElements p (coordFun G) ⊓ vanishingOnSubgroup G G₁) ⊔ span E (Set.range β) ∧
      LinearIndependent E (fun j => restrictToSubgroup G G₁ h1G (β j)) := by
  classical
  have : Fintype G₁ := h1.fintype
  let ρ : additiveElements (E := E) p (coordFun G) →ₗ[E] (G₁ → E) := (restrictToSubgroup G G₁ h1G).comp (additiveElements p (coordFun G)).subtype
  let R := LinearMap.range ρ
  let bR := Module.finBasis E R
  have hpre : ∀ j, ∃ a : additiveElements (E := E) p (coordFun G), ρ a = (bR j : G₁ → E) := fun j => (bR j).2
  choose pre hpre using hpre
  refine ⟨finrank E R, fun j => (pre j).1, fun j => (pre j).2, ?_, ?_⟩
  · intro a ha
    let c := bR.repr ⟨ρ ⟨a, ha⟩, LinearMap.mem_range_self _ _⟩
    have hsum := bR.sum_repr ⟨ρ ⟨a, ha⟩, LinearMap.mem_range_self _ _⟩
    have hu : a - ∑ j, c j • (pre j).1 ∈ additiveElements (E := E) p (coordFun G) ⊓ vanishingOnSubgroup G G₁ := by
      refine mem_inf.2 ⟨sub_mem ha (sum_mem fun j _ => smul_mem _ _ (pre j).2), ?_⟩
      rw [mem_vanishingOnSubgroup_iff G G₁ h1G, map_sub, map_sum]
      have h2 := congrArg Subtype.val hsum
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
      have h3 : ∀ j, restrictToSubgroup G G₁ h1G (c j • (pre j).1) = c j • (bR j : G₁ → E) := by
        intro j; rw [map_smul, ← hpre j]; rfl
      simp only [h3]
      rw [h2]
      exact sub_self _
    have : a = (a - ∑ j, c j • (pre j).1) + ∑ j, c j • (pre j).1 := by abel
    rw [this]
    exact add_mem (mem_sup_left hu)
      (mem_sup_right (sum_mem fun j _ => smul_mem _ _ (subset_span ⟨j, rfl⟩)))
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have h1 : ∑ j, c j • bR j = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero]
      rw [← hc]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hpre j]; rfl
    exact Fintype.linearIndependent_iff.1 bR.linearIndependent c h1

end
end
end Desingularization.SemistableReduction.AnalyticFrames.AdditiveSeries

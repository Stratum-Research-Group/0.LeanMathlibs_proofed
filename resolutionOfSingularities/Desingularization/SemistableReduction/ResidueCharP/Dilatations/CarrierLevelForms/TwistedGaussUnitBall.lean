import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.RankOneBase
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.GradedSubring
open scoped NNReal

universe u
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals
open AddMonoidAlgebra

section
variable {G : Type*} [AddCommGroup G] {ι : Type*}

def characterSubmonoid (ω : ι → Multiplicative G →* ℝ≥0) : AddSubmonoid G where
  carrier := {a | ∀ i, ω i (Multiplicative.ofAdd a) ≤ 1}
  zero_mem' := fun i => by rw [ofAdd_zero, map_one]
  add_mem' := by
    intro a b ha hb i
    rw [ofAdd_add, map_mul]; exact mul_le_one' (ha i) (hb i)

theorem mem_characterSubmonoid_of_forall_nsmul_mem_add (ω : ι → Multiplicative G →* ℝ≥0) (F : Finset G) (g : G)
    (h : ∀ j : ℕ, ∃ m ∈ characterSubmonoid ω, ∃ f ∈ F, j • g = m + f) : g ∈ characterSubmonoid ω := by
  intro i
  by_contra hlt
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (F.sup fun f => ω i (Multiplicative.ofAdd f)) (not_le.1 hlt)
  obtain ⟨m, hm, f, hf, he⟩ := h j
  have h1 : ω i (Multiplicative.ofAdd g) ^ j = ω i (Multiplicative.ofAdd m) * ω i (Multiplicative.ofAdd f) := by
    rw [← map_pow, ← ofAdd_nsmul, he, ofAdd_add, map_mul]
  have h2 : ω i (Multiplicative.ofAdd f) ≤ F.sup fun f => ω i (Multiplicative.ofAdd f) :=
    Finset.le_sup (f := fun f => ω i (Multiplicative.ofAdd f)) hf
  rw [h1] at hj
  exact absurd (lt_of_lt_of_le hj (mul_le_of_le_one_left' (hm i))) (not_lt.2 h2)
end

section
variable {k : Type*} [Field k] {G : Type*} [AddCommGroup G]

def characterTwist (χ : Multiplicative G →* k) : AddMonoidAlgebra k G →ₐ[k] AddMonoidAlgebra k G :=
  lift k _ G
    { toFun := fun a => single (Multiplicative.toAdd a) (χ a)
      map_one' := by simp [one_def]
      map_mul' := fun a b => by simp [single_mul_single] }

theorem characterTwist_single (χ : Multiplicative G →* k) (a : G) (b : k) :
    characterTwist χ (single a b) = single a (b * χ (Multiplicative.ofAdd a)) := by
  simp [characterTwist, lift_single]

theorem characterTwist_coeff (χ : Multiplicative G →* k) (x : AddMonoidAlgebra k G) (a : G) :
    (characterTwist χ x).coeff a = x.coeff a * χ (Multiplicative.ofAdd a) := by
  classical
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, coeff_add, coeff_add, Finsupp.add_apply, Finsupp.add_apply, hx, hy, add_mul]
  | single b c =>
    rw [characterTwist_single, coeff_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; rfl
    · rw [zero_mul]
end

section
variable {kk : Type u} [Field kk] (g : RankOneBase kk)

def residueOrZero (x : g.Eb) : kk := open Classical in if h : g.vE x ≤ 1 then g.ρ ⟨x, h⟩ else 0

variable {g}
theorem residueOrZero_eq_residueMap {x : g.Eb} (h : g.vE x ≤ 1) : residueOrZero g x = g.ρ ⟨x, h⟩ := dif_pos h
theorem residueOrZero_zero : residueOrZero g 0 = 0 := by
  rw [residueOrZero_eq_residueMap (by simp)]; exact map_zero g.ρ
theorem residueOrZero_one : residueOrZero g 1 = 1 := by
  rw [residueOrZero_eq_residueMap (by simp)]; exact map_one g.ρ
theorem residueOrZero_add {x y : g.Eb} (hx : g.vE x ≤ 1) (hy : g.vE y ≤ 1) : residueOrZero g (x + y) = residueOrZero g x + residueOrZero g y := by
  rw [residueOrZero_eq_residueMap hx, residueOrZero_eq_residueMap hy, residueOrZero_eq_residueMap (g.vE.map_add_le hx hy)]; exact map_add g.ρ ⟨x, hx⟩ ⟨y, hy⟩
theorem residueOrZero_neg {x : g.Eb} (hx : g.vE x ≤ 1) : residueOrZero g (-x) = -residueOrZero g x := by
  rw [residueOrZero_eq_residueMap hx, residueOrZero_eq_residueMap (by rwa [Valuation.map_neg])]; exact map_neg g.ρ ⟨x, hx⟩
theorem residueOrZero_mul {x y : g.Eb} (hx : g.vE x ≤ 1) (hy : g.vE y ≤ 1) : residueOrZero g (x * y) = residueOrZero g x * residueOrZero g y := by
  rw [residueOrZero_eq_residueMap hx, residueOrZero_eq_residueMap hy, residueOrZero_eq_residueMap (by rw [map_mul]; exact mul_le_one' hx hy)]; exact map_mul g.ρ ⟨x, hx⟩ ⟨y, hy⟩
theorem residueOrZero_eq_zero_iff {x : g.Eb} (hx : g.vE x ≤ 1) : residueOrZero g x = 0 ↔ g.vE x < 1 := by
  rw [residueOrZero_eq_residueMap hx]; exact g.ρ_ker ⟨x, hx⟩

variable (g) (G : Type) [AddCommGroup G]

def mapIntegers : AddMonoidAlgebra g.vE.integer G →+* AddMonoidAlgebra g.Eb G := mapRingHom G g.vE.integer.subtype

theorem mapIntegers_coeff (w : AddMonoidAlgebra g.vE.integer G) (a : G) : (mapIntegers g G w).coeff a = (w.coeff a : g.Eb) := by
  rw [mapIntegers, coeff_mapRingHom]; rfl

theorem mapIntegers_injective : Function.Injective (mapIntegers g G) := by
  intro x y h
  refine coeff_injective (Finsupp.ext fun a => Subtype.ext ?_)
  rw [← mapIntegers_coeff, ← mapIntegers_coeff, h]

theorem mem_range_mapIntegers_of_valuation_coeff_le_one (y : AddMonoidAlgebra g.Eb G) (hy : ∀ a, g.vE (y.coeff a) ≤ 1) : y ∈ (mapIntegers g G).range := by
  rw [← sum_coeff_single y]
  exact Subring.sum_mem _ fun a _ => ⟨single a ⟨y.coeff a, hy a⟩, by rw [mapIntegers, mapRingHom_single]; rfl⟩

variable {G}
def twistedGaussUnitBall (χ : Multiplicative G →* g.Eb) : Subring (AddMonoidAlgebra g.Eb G) :=
  (mapIntegers g G).range.comap (characterTwist χ).toRingHom

variable {g}
theorem mem_twistedGaussUnitBall {χ : Multiplicative G →* g.Eb} {x : AddMonoidAlgebra g.Eb G} :
    x ∈ twistedGaussUnitBall g χ ↔ ∀ a, g.vE (x.coeff a * χ (Multiplicative.ofAdd a)) ≤ 1 := by
  constructor
  · rintro ⟨w, hw⟩ a
    have hw' : mapIntegers g G w = characterTwist χ x := hw
    rw [← characterTwist_coeff, ← hw', mapIntegers_coeff]
    exact (w.coeff a).2
  · intro h
    exact mem_range_mapIntegers_of_valuation_coeff_le_one g G (characterTwist χ x) fun a => by rw [characterTwist_coeff]; exact h a

theorem exists_mapIntegers_eq_characterTwist (χ : Multiplicative G →* g.Eb) (x : twistedGaussUnitBall g χ) : ∃ w, mapIntegers g G w = characterTwist χ (x : AddMonoidAlgebra g.Eb G) := x.2

def unitBallLift (χ : Multiplicative G →* g.Eb) : twistedGaussUnitBall g χ →+* AddMonoidAlgebra g.vE.integer G where
  toFun x := Classical.choose (exists_mapIntegers_eq_characterTwist χ x)
  map_one' := mapIntegers_injective g G (by rw [Classical.choose_spec (exists_mapIntegers_eq_characterTwist χ 1)]; simp)
  map_zero' := mapIntegers_injective g G (by rw [Classical.choose_spec (exists_mapIntegers_eq_characterTwist χ 0)]; simp)
  map_mul' x y := mapIntegers_injective g G (by
    rw [map_mul, Classical.choose_spec (exists_mapIntegers_eq_characterTwist χ (x * y)), Classical.choose_spec (exists_mapIntegers_eq_characterTwist χ x),
      Classical.choose_spec (exists_mapIntegers_eq_characterTwist χ y)]; simp)
  map_add' x y := mapIntegers_injective g G (by
    rw [map_add, Classical.choose_spec (exists_mapIntegers_eq_characterTwist χ (x + y)), Classical.choose_spec (exists_mapIntegers_eq_characterTwist χ x),
      Classical.choose_spec (exists_mapIntegers_eq_characterTwist χ y)]; simp)

theorem mapIntegers_unitBallLift (χ : Multiplicative G →* g.Eb) (x : twistedGaussUnitBall g χ) :
    mapIntegers g G (unitBallLift χ x) = characterTwist χ (x : AddMonoidAlgebra g.Eb G) := Classical.choose_spec (exists_mapIntegers_eq_characterTwist χ x)

def unitBallReduction (χ : Multiplicative G →* g.Eb) : twistedGaussUnitBall g χ →+* AddMonoidAlgebra kk G :=
  (mapRingHom G g.ρ).comp (unitBallLift χ)

theorem unitBallReduction_coeff (χ : Multiplicative G →* g.Eb) (x : twistedGaussUnitBall g χ) (a : G) :
    (unitBallReduction χ x).coeff a = residueOrZero g ((x : AddMonoidAlgebra g.Eb G).coeff a * χ (Multiplicative.ofAdd a)) := by
  rw [residueOrZero_eq_residueMap (mem_twistedGaussUnitBall.1 x.2 a)]
  change (mapRingHom G g.ρ (unitBallLift χ x)).coeff a = _
  rw [coeff_mapRingHom]
  congr 1
  refine Subtype.ext ?_
  rw [← mapIntegers_coeff, mapIntegers_unitBallLift, characterTwist_coeff]
end

end Desingularization.SemistableReduction.LevelIdeals

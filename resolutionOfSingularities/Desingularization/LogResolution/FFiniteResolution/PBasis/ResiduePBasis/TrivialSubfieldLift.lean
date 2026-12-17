import Desingularization.LogResolution.FFiniteResolution.PBasis.ResiduePBasis.GroundFieldChangePropositions
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.TrivialSubfieldLift

open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

universe u

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem le_one_of_forall_exists_sub_lt (A : Subring Ω) (hA : ∀ x ∈ A, w x ≤ 1) {x : Ω}
    (hx : ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ A, w (x - y) < ε) : w x ≤ 1 := by
  obtain ⟨y, hy, hxy⟩ := hx 1 one_pos
  rw [show x = y + (x - y) by ring]
  exact (w.map_add _ _).trans (max_le (hA y hy) hxy.le)

def closureSubring (A : Subring Ω) (hA : ∀ x ∈ A, w x ≤ 1) : Subring Ω where
  carrier := {x | ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ A, w (x - y) < ε}
  mul_mem' := by
    intro x x' hx hx' ε hε
    obtain ⟨y, hy, h1⟩ := hx ε hε
    obtain ⟨y', hy', h2⟩ := hx' ε hε
    refine ⟨y * y', A.mul_mem hy hy', ?_⟩
    rw [show x * x' - y * y' = x * (x' - y') + (x - y) * y' by ring]
    refine w.map_add_lt ?_ ?_
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (le_one_of_forall_exists_sub_lt w A hA hx)) h2
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (hA y' hy')) h1
  one_mem' := fun ε hε => ⟨1, A.one_mem, by simpa using hε⟩
  add_mem' := by
    intro x x' hx hx' ε hε
    obtain ⟨y, hy, h1⟩ := hx ε hε
    obtain ⟨y', hy', h2⟩ := hx' ε hε
    refine ⟨y + y', A.add_mem hy hy', ?_⟩
    rw [show x + x' - (y + y') = (x - y) + (x' - y') by ring]
    exact w.map_add_lt h1 h2
  zero_mem' := fun ε hε => ⟨0, A.zero_mem, by simpa using hε⟩
  neg_mem' := by
    intro x hx ε hε
    obtain ⟨y, hy, h1⟩ := hx ε hε
    refine ⟨-y, A.neg_mem hy, ?_⟩
    rw [show -x - -y = -(x - y) by ring, Valuation.map_neg]; exact h1

theorem le_one_of_mem_closureSubring {A : Subring Ω} (hA : ∀ x ∈ A, w x ≤ 1) : ∀ x ∈ closureSubring w A hA, w x ≤ 1 :=
  fun _ hx => le_one_of_forall_exists_sub_lt w A hA hx

theorem le_closureSubring {A : Subring Ω} (hA : ∀ x ∈ A, w x ≤ 1) : A ≤ closureSubring w A hA :=
  fun x hx ε hε => ⟨x, hx, by simpa using hε⟩

def closedBallIdeal (C : Subring Ω) (hC : ∀ x ∈ C, w x ≤ 1) (r : ℝ≥0) : Ideal C where
  carrier := {x | w (x : Ω) ≤ r}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq, Subring.coe_add] at ha hb ⊢
    exact (w.map_add _ _).trans (max_le ha hb)
  zero_mem' := by simp
  smul_mem' := fun c x hx => by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul, map_mul] at hx ⊢
    exact (mul_le_of_le_one_left zero_le (hC c c.2)).trans hx

theorem mem_closedBallIdeal {C : Subring Ω} {hC : ∀ x ∈ C, w x ≤ 1} {r : ℝ≥0} {x : C} :
    x ∈ closedBallIdeal w C hC r ↔ w (x : Ω) ≤ r := Iff.rfl

def openUnitBallIdeal (C : Subring Ω) (hC : ∀ x ∈ C, w x ≤ 1) : Ideal C where
  carrier := {x | w (x : Ω) < 1}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq, Subring.coe_add] at ha hb ⊢
    exact w.map_add_lt ha hb
  zero_mem' := by simp
  smul_mem' := fun c x hx => by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul, map_mul] at hx ⊢
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hC c c.2)) hx

theorem mem_openUnitBallIdeal {C : Subring Ω} {hC : ∀ x ∈ C, w x ≤ 1} {x : C} :
    x ∈ openUnitBallIdeal w C hC ↔ w (x : Ω) < 1 := Iff.rfl

end

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (p : ℕ) [hp : Fact p.Prime]

theorem pow_pow_le_pow_pow_of_le (ρ : ℝ≥0) (hρ : ρ ≤ 1) {m n : ℕ} (h : m ≤ n) : ρ ^ (p ^ n) ≤ ρ ^ (p ^ m) :=
  pow_le_pow_of_le_one zero_le hρ (Nat.pow_le_pow_right hp.out.pos h)

theorem exists_pow_pow_lt (ρ : ℝ≥0) (hρ : ρ < 1) (ε : ℝ≥0) (hε : 0 < ε) : ∃ k, ρ ^ (p ^ k) < ε := by
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one hε hρ
  exact ⟨n, lt_of_le_of_lt (pow_le_pow_of_le_one zero_le hρ.le (Nat.lt_pow_self hp.out.one_lt).le) hn⟩

theorem pow_mem_closedBallIdeal_pow_pow_succ (C : Subring Ω) (hC : ∀ x ∈ C, w x ≤ 1) (ρ : ℝ≥0) (k : ℕ) (x : C)
    (hx : x ∈ closedBallIdeal w C hC (ρ ^ (p ^ k))) : x ^ p ∈ closedBallIdeal w C hC (ρ ^ (p ^ (k+1))) := by
  rw [mem_closedBallIdeal] at hx ⊢
  rw [SubmonoidClass.coe_pow, map_pow, pow_succ, pow_mul]
  exact pow_le_pow_left₀ zero_le hx p

theorem eq_zero_of_forall_mem_closedBallIdeal (C : Subring Ω) (hC : ∀ x ∈ C, w x ≤ 1) (ρ : ℝ≥0) (hρ : ρ < 1) (x : C)
    (hx : ∀ k, x ∈ closedBallIdeal w C hC (ρ ^ (p ^ k))) : x = 0 := by
  by_contra hne
  have hpos : 0 < w (x : Ω) := by
    rw [pos_iff_ne_zero, Ne, Valuation.zero_iff]; exact_mod_cast hne
  obtain ⟨k, hk⟩ := exists_pow_pow_lt p ρ hρ _ hpos
  exact absurd (hx k) (not_le.mpr hk)

theorem exists_sub_mem_closedBallIdeal_of_isCompleteValuation (hw : IsCompleteValuation w) (A : Subring Ω) (hA : ∀ x ∈ A, w x ≤ 1) (ρ : ℝ≥0) (hρ : ρ < 1)
    (f : ℕ → closureSubring w A hA)
    (hf : ∀ k, f (k+1) - f k ∈ closedBallIdeal w _ (le_one_of_mem_closureSubring w hA) (ρ ^ (p ^ k))) :
    ∃ L, ∀ k, L - f k ∈ closedBallIdeal w _ (le_one_of_mem_closureSubring w hA) (ρ ^ (p ^ k)) := by
  let J : ℕ → Ideal (closureSubring w A hA) := fun k => closedBallIdeal w _ (le_one_of_mem_closureSubring w hA) (ρ ^ (p ^ k))
  have hJle : ∀ k, J (k+1) ≤ J k := fun k x hx => le_trans hx (pow_pow_le_pow_pow_of_le p ρ hρ.le k.le_succ)
  have hc : ∀ {m n : ℕ}, m ≤ n → w ((f n : Ω) - f m) ≤ ρ ^ (p ^ m) := fun h =>
    Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.sub_mem_of_le_of_forall_succ_sub_mem J hJle f hf h
  have hcau : ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, w ((f m : Ω) - f n) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_pow_lt p ρ hρ ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [show (f m : Ω) - f n = ((f m : Ω) - f N) - ((f n : Ω) - f N) by ring]
    exact lt_of_le_of_lt (w.map_sub_le (hc hm) (hc hn)) hN
  obtain ⟨y, hy⟩ := hw (fun n => (f n : Ω)) hcau
  have hyC : y ∈ closureSubring w A hA := by
    intro ε hε
    obtain ⟨N, hN⟩ := hy ε hε
    obtain ⟨z, hz, hfz⟩ := (f N).2 ε hε
    refine ⟨z, hz, ?_⟩
    rw [show y - z = ((f N : Ω) - z) - ((f N : Ω) - y) by ring]
    exact w.map_sub_lt hfz (hN N le_rfl)
  refine ⟨⟨y, hyC⟩, fun k => ?_⟩
  show w (y - f k) ≤ ρ ^ (p ^ k)
  by_contra hne
  replace hne := not_le.mp hne
  obtain ⟨N, hN⟩ := hy _ (lt_of_le_of_lt zero_le hne)
  have h1 : w ((f (max N k) : Ω) - y) < w (y - f k) := hN (max N k) (le_max_left _ _)
  have h2 := hc (le_max_right N k)
  have key := w.map_sub_lt (lt_of_le_of_lt h2 hne) h1
  rw [show ((f (max N k) : Ω) - f k) - ((f (max N k) : Ω) - y) = y - f k by ring] at key
  exact lt_irrefl _ key

end

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (p : ℕ) [hp : Fact p.Prime]

theorem openUnitBallIdeal_isMaximal (A : Subring Ω) (hA : ∀ x ∈ A, w x ≤ 1) (hinv : ∀ x ∈ A, w x = 1 → x⁻¹ ∈ A) :
    (openUnitBallIdeal w A hA).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨by simp [mem_openUnitBallIdeal], fun J x _ hx hxJ => ?_⟩
  have h1 : w (x : Ω) = 1 := le_antisymm (hA x x.2) (not_lt.mp hx)
  have hx0 : (x : Ω) ≠ 0 := fun h => by simp [h] at h1
  have e : (1 : A) = ⟨(x : Ω)⁻¹, hinv x x.2 h1⟩ * x := Subtype.ext (by simp [hx0])
  rw [e]; exact J.mul_mem_left _ hxJ

theorem valuation_natCast_eq_one [CharP Ω p] (n : ℕ) (hn : (n : Ω) ≠ 0) : w (n : Ω) = 1 := by
  have hz : (n : ZMod p) ≠ 0 := by
    intro h; apply hn
    rw [← map_natCast (ZMod.castHom (dvd_refl p) Ω) n, h, map_zero]
  have h1 := ZMod.pow_card_sub_one_eq_one hz
  have h2 : (n : Ω) ^ (p - 1) = 1 := by
    rw [← map_natCast (ZMod.castHom (dvd_refl p) Ω) n, ← map_pow, h1, map_one]
  have h3 : w (n : Ω) ^ (p - 1) = 1 := by rw [← map_pow, h2, map_one]
  exact (pow_eq_one_iff.mp h3).resolve_right (by have := hp.out.two_le; omega)

theorem charP_quotient_openUnitBallIdeal [CharP Ω p] (A : Subring Ω) (hA : ∀ x ∈ A, w x ≤ 1) : CharP (A ⧸ openUnitBallIdeal w A hA) p := by
  refine CharP.quotient' p _ fun n hn => ?_
  by_contra hne
  have hne' : (n : Ω) ≠ 0 := fun h => hne (Subtype.ext (by simp [h]))
  have := valuation_natCast_eq_one w p n hne'
  rw [mem_openUnitBallIdeal] at hn
  simp [this] at hn

theorem isPBasis_comp_of_bijective {R S : Type*} [CommRing R] [CommRing S] {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → R)
    (ht : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p t) (e : R →+* S) (he : Function.Bijective e) : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (e ∘ t) := by
  intro f
  obtain ⟨r, rfl⟩ := he.2 f
  obtain ⟨a, ha, hu⟩ := ht r
  refine ⟨fun I => e (a I), ?_, ?_⟩
  · show e r = _
    rw [ha]; simp [map_sum, map_mul, map_pow, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.map_pMonomial]
  · intro b hb
    choose b' hb' using fun I => he.2 (b I)
    have : b' = a := hu b' (he.1 (by rw [hb]; simp [map_sum, map_mul, map_pow, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.map_pMonomial, hb']))
    funext I; rw [← hb' I, this]

theorem isPBasis_quotient_openUnitBallIdeal [CharP Ω p] (A : Subring Ω) (hA : ∀ x ∈ A, w x ≤ 1) {ι : Type} [Fintype ι] [DecidableEq ι]
    (u : ι → Ω) (hu : ∀ i, u i ∈ A) (h : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.IsResiduePBasisOfSubring w p A u) :
    haveI := charP_quotient_openUnitBallIdeal w p A hA
    Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (fun i => Ideal.Quotient.mk (openUnitBallIdeal w A hA) (⟨u i, hu i⟩ : A)) := by
  have := charP_quotient_openUnitBallIdeal w p A hA
  set nn := openUnitBallIdeal w A hA
  let u' : ι → A := fun i => ⟨u i, hu i⟩
  have hsum : ∀ c : (ι → Fin p) → A, ((∑ I, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p u' I * c I ^ p : A) : Ω) =
      ∑ I, (∏ i, u i ^ (I i : ℕ)) * (c I : Ω) ^ p := by
    intro c; simp [Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial, u']
  have hmk : ∀ c : (ι → Fin p) → A, Ideal.Quotient.mk nn (∑ I, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p u' I * c I ^ p) =
      ∑ I, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p (fun i => Ideal.Quotient.mk nn (u' i)) I * (Ideal.Quotient.mk nn (c I)) ^ p := by
    intro c; simp only [map_sum, map_mul, map_pow, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.map_pMonomial]; rfl
  have indep : ∀ c : (ι → Fin p) → A ⧸ nn,
      ∑ I, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p (fun i => Ideal.Quotient.mk nn (u' i)) I * c I ^ p = 0 → ∀ I, c I = 0 := by
    intro c hc
    choose c' hc' using fun I => Ideal.Quotient.mk_surjective (c I)
    have h0 : Ideal.Quotient.mk nn (∑ I, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p u' I * c' I ^ p) = 0 := by
      rw [hmk]; simp only [hc']; exact hc
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_openUnitBallIdeal, hsum] at h0
    intro I
    rw [← hc' I, Ideal.Quotient.eq_zero_iff_mem, mem_openUnitBallIdeal]
    exact h.2.2 (fun I => (c' I : Ω)) (fun I => (c' I).2) h0 I
  intro f
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective f
  obtain ⟨a, haA, hlt⟩ := h.2.1 g g.2
  let a' : (ι → Fin p) → A := fun I => ⟨a I, haA I⟩
  have hex : Ideal.Quotient.mk nn g =
      ∑ I, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p (fun i => Ideal.Quotient.mk nn (u' i)) I * (Ideal.Quotient.mk nn (a' I)) ^ p := by
    rw [← hmk, Ideal.Quotient.eq, mem_openUnitBallIdeal]
    simpa [Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial, u', a'] using hlt
  refine ⟨fun I => Ideal.Quotient.mk nn (a' I), hex, fun b hb => ?_⟩
  have hz := indep (fun I => b I - Ideal.Quotient.mk nn (a' I)) (by
    simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib]
    rw [← hb, ← hex, sub_self])
  funext I; exact sub_eq_zero.mp (hz I)

end

section
variable (p : ℕ) [hp : Fact p.Prime]

theorem existsTrivialSubfieldLiftOfCenterResidue : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.ExistsTrivialSubfieldLiftOfCenterResidue.{u} p := by
  intro _ Ω _ _ w hw κ L D _ hDL ρ₀ hρ₀ hgap ι _ _ u hu hres
  have hA : ∀ x ∈ centerLocalizationSubring w D, w x ≤ 1 := by
    rintro _ ⟨g, hg, h, hh, hw1, rfl⟩
    rw [map_div₀, hw1, div_one]; exact (hDL g hg).2
  have hinv : ∀ x ∈ centerLocalizationSubring w D, w x = 1 → x⁻¹ ∈ centerLocalizationSubring w D := by
    rintro _ ⟨g, hg, h, hh, hw1, rfl⟩ hx
    rw [map_div₀, hw1, div_one] at hx
    exact ⟨h, hh, g, hg, hx, by rw [inv_div]⟩
  have hAL : ∀ x ∈ centerLocalizationSubring w D, x ∈ L := by
    rintro _ ⟨g, hg, h, hh, _, rfl⟩
    exact L.div_mem (hDL g hg).1 (hDL h hh).1
  set A := centerLocalizationSubring w D with hAdef
  set nn := openUnitBallIdeal w A hA with hnn
  have hmax : nn.IsMaximal := openUnitBallIdeal_isMaximal w A hA hinv
  have hchar : CharP (A ⧸ nn) p := charP_quotient_openUnitBallIdeal w p A hA
  letI : Field (A ⧸ nn) := Ideal.Quotient.field nn
  set C := closureSubring w A hA with hCdef
  have hC : ∀ x ∈ C, w x ≤ 1 := le_one_of_mem_closureSubring w hA
  let J : ℕ → Ideal C := fun k => closedBallIdeal w C hC (ρ₀ ^ (p ^ k))
  let incl : A →+* C := Subring.inclusion (le_closureSubring w hA)
  have hnnJ : ∀ y ∈ nn, (Ideal.Quotient.mk (J 0)).comp incl y = 0 := fun y hy => by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    show w (y : Ω) ≤ ρ₀ ^ (p ^ 0)
    rw [pow_zero, pow_one]; exact hgap y y.2 hy
  let ψ₀ : (A ⧸ nn) →+* C ⧸ J 0 := Ideal.Quotient.lift nn ((Ideal.Quotient.mk (J 0)).comp incl) hnnJ
  have ht := isPBasis_quotient_openUnitBallIdeal w p A hA u hu hres
  obtain ⟨φ, hφ0, hφt⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.exists_ringHom_lift_of_filtration ht J (fun k x hx => pow_mem_closedBallIdeal_pow_pow_succ w p C hC ρ₀ k x hx)
    (fun k x hx => le_trans hx (pow_pow_le_pow_pow_of_le p ρ₀ hρ₀.le k.le_succ)) (eq_zero_of_forall_mem_closedBallIdeal w p C hC ρ₀ hρ₀)
    (exists_sub_mem_closedBallIdeal_of_isCompleteValuation w p hw A hA ρ₀ hρ₀) (fun i => incl ⟨u i, hu i⟩) ψ₀ (fun i => Ideal.Quotient.lift_mk _ _ _)
  let ψ : (A ⧸ nn) →+* Ω := C.subtype.comp φ
  have hclose : ∀ y : A, w (ψ (Ideal.Quotient.mk nn y) - y) ≤ ρ₀ := by
    intro y
    have h := congrArg (fun g => g (Ideal.Quotient.mk nn y)) hφ0
    simp only [RingHom.comp_apply, ψ₀, Ideal.Quotient.lift_mk] at h
    have h2 : φ (Ideal.Quotient.mk nn y) - incl y ∈ J 0 := Ideal.Quotient.eq.mp h
    have h3 : w ((φ (Ideal.Quotient.mk nn y) : Ω) - (y : Ω)) ≤ ρ₀ ^ (p ^ 0) := h2
    rw [pow_zero, pow_one] at h3; exact h3
  have hbij := ψ.rangeRestrictField_bijective
  refine ⟨ψ.fieldRange, ψ.rangeRestrictField.comp (Ideal.Quotient.mk nn), ρ₀, hρ₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hbij.2.comp Ideal.Quotient.mk_surjective
  · intro y
    rw [RingHom.comp_apply, map_eq_zero_iff _ hbij.1, Ideal.Quotient.eq_zero_iff_mem]; rfl
  · intro y; exact hclose y
  · intro i
    show ((φ (Ideal.Quotient.mk nn ⟨u i, hu i⟩) : C) : Ω) = u i
    rw [hφt i]; rfl
  · exact isPBasis_comp_of_bijective p _ ht ψ.rangeRestrictField hbij
  · rintro _ ⟨r, rfl⟩ ε hε
    obtain ⟨y, hy, hlt⟩ := (φ r).2 ε hε
    exact ⟨y, hAL y hy, hlt⟩
  · intro z hz
    obtain ⟨r, hr⟩ := hbij.2 z
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective r
    have hz' : ψ (Ideal.Quotient.mk nn y) = (z : Ω) := by rw [← hr]; rfl
    have hy0 : Ideal.Quotient.mk nn y ≠ 0 := by
      rintro h0; apply hz; rw [← hr, h0, map_zero]
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem, hnn, mem_openUnitBallIdeal] at hy0
    have hy1 : w (y : Ω) = 1 := le_antisymm (hA y y.2) (not_lt.mp hy0)
    have hcl := hclose y
    rw [← hz', show ψ (Ideal.Quotient.mk nn y) = (y : Ω) + (ψ (Ideal.Quotient.mk nn y) - y) by ring,
      Valuation.map_add_eq_of_lt_left, hy1]
    rw [hy1]; exact lt_of_le_of_lt hcl hρ₀

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.TrivialSubfieldLift

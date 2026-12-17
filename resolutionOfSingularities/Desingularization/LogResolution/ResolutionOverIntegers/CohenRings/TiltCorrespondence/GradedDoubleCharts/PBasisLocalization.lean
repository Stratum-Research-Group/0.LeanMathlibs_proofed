import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradingOfTiltDoubleChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.FrobeniusFiniteEssFiniteType
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension 
universe u

variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_one_add_mul_pow_mul_eq_relFrobenius {A : Type u} [CommRing A] [CharP A p] (hF : (frobenius A p).Finite) {d : ℕ} (t : Fin d → A) (π : A)
    (h : ∀ a : A, ∃ c z, a = relFrobenius p t c + π ^ p * z) :
    ∃ e : A, ∀ a : A, ∃ c, (1 + π * e) ^ p * a = relFrobenius p t c := by
  let Ap := (frobenius A p).range
  have hfin : Module.Finite Ap A := by
    have hk' : ((algebraMap Ap A).comp (frobenius A p).rangeRestrict).Finite := by
      convert hF using 1
      ext x; rfl
    exact RingHom.finite_algebraMap.1 (RingHom.Finite.of_comp_finite hk')
  let N : Submodule Ap A := Submodule.span Ap (Set.range (NilpotentLifting.monomial (p := p) t))
  let π' : Ap := ⟨π ^ p, π, rfl⟩
  obtain ⟨r, hr1, hr⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul (Ideal.span {π'})
    (⊤ : Submodule Ap (A ⧸ N)) Module.Finite.fg_top (fun x _ => by
      obtain ⟨a, rfl⟩ := N.mkQ_surjective x
      obtain ⟨c, z, rfl⟩ := h a
      have h1 : N.mkQ (relFrobenius p t c) = 0 := (Submodule.Quotient.mk_eq_zero N).2 (N.sum_mem fun a _ =>
        N.smul_mem (⟨c a ^ p, c a, rfl⟩ : Ap) (Submodule.subset_span ⟨a, rfl⟩))
      rw [map_add, h1, zero_add, show π ^ p * z = π' • z from rfl, map_smul]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top)
  obtain ⟨⟨_, e, rfl⟩, he⟩ := Ideal.mem_span_singleton'.1 hr1
  refine ⟨e, fun a => ?_⟩
  have h2 : r • a ∈ N := (Submodule.Quotient.mk_eq_zero N).1 (hr (N.mkQ a) Submodule.mem_top)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ap).1 h2
  choose c' hc' using fun a => (c a).2
  have he' : e ^ p * π ^ p = (r : A) - 1 := congrArg Subtype.val he
  refine ⟨c', ?_⟩
  rw [add_pow_char, one_pow, mul_pow, mul_comm (π ^ p), he', add_sub_cancel]
  refine hc.symm.trans (Finset.sum_congr rfl fun a _ => ?_)
  show (c a : A) * _ = _
  rw [← hc' a]; rfl

variable {k L : Type u} [CommRing k] [Field L] [Algebra k L] {j : ℕ} {G : TorusGrading k L j} {A : Subalgebra k L}

theorem mem_of_sub_mem_iSup_piece_ne (N : (Fin j → ℤ) → AddSubgroup A) (hN : ∀ w, ∀ a ∈ N w, (a : L) ∈ G.pc w) {y a : A} {l : Fin j → ℤ}
    (hy : y ∈ ⨆ w, N w) (ha : (a : L) ∈ G.pc l) (hd : ((y - a : A) : L) ∈ ⨆ (w) (_ : w ≠ l), G.pc w) : a ∈ N l := by
  have split : ∃ b ∈ N l, ((y - b : A) : L) ∈ ⨆ (w) (_ : w ≠ l), G.pc w := by
    refine AddSubgroup.iSup_induction
      (C := fun r => ∃ b ∈ N l, ((r - b : A) : L) ∈ ⨆ (w) (_ : w ≠ l), G.pc w) _ hy (fun w b hb => ?_)
      ⟨0, zero_mem _, by simp⟩ ?_
    · by_cases e : w = l
      · subst e; exact ⟨b, hb, by simp⟩
      · exact ⟨0, zero_mem _, by
          rw [sub_zero]; exact Submodule.mem_iSup_of_mem w (Submodule.mem_iSup_of_mem e (hN w b hb))⟩
    · rintro x y ⟨a, ha, h⟩ ⟨b, hb, h'⟩
      refine ⟨a + b, add_mem ha hb, ?_⟩
      rw [show x + y - (a + b) = (x - a) + (y - b) by ring]
      exact add_mem h h'
  obtain ⟨b, hb, h⟩ := split
  have hz : ((a - b : A) : L) = 0 := (Submodule.disjoint_def.1 (G.indep l)) _ (sub_mem ha (hN l b hb)) (by
    rw [show a - b = (y - b) - (y - a) by ring]; exact sub_mem h hd)
  rw [show a = b from sub_eq_zero.1 (Subtype.ext hz)]
  exact hb

theorem exists_one_add_mul_mem_piece_zero [CharP A p] (hA : G.IsHomogeneous A) {d : ℕ} (t : Fin d → A) (ht : ∀ i, ∃ w, (t i : L) ∈ G.pc w) (π : A)
    {dπ : Fin j → ℤ} (hπ : (π : L) ∈ G.pc dπ) (e : A) (h : ∀ a : A, ∃ c, (1 + π * e) ^ p * a = relFrobenius p t c) :
    ∃ e₀ : A, ((1 + π * e₀ : A) : L) ∈ G.pc 0 ∧ ∀ a : A, ∃ c, (1 + π * e₀) ^ p * a = relFrobenius p t c := by
  have h0 : (p : A) = 0 := CharP.cast_eq_zero A p
  let N : (Fin j → ℤ) → AddSubgroup A := fun w =>
    { carrier := {a | (a : L) ∈ G.pc w ∧ ∃ c, a = relFrobenius p t c}
      zero_mem' := ⟨zero_mem _, 0, by simp [relFrobenius, hp.out.ne_zero]⟩
      add_mem' := by
        rintro _ _ ⟨h1, c, rfl⟩ ⟨h2, c', rfl⟩
        exact ⟨add_mem h1 h2, fun a => c a + c' a, (FrobeniusIdealRefinement.relFrobenius_add hp.out h0 t c c').symm⟩
      neg_mem' := by
        rintro _ ⟨h1, c, rfl⟩
        refine ⟨neg_mem h1, fun a => (0 : (Fin d → Fin p) → A) a - c a, ?_⟩
        rw [FrobeniusIdealRefinement.relFrobenius_sub hp.out h0]
        simp [relFrobenius, hp.out.ne_zero] }
  have hsingle : ∀ (I : Fin d → Fin p) (c : A), c ^ p * NilpotentLifting.monomial t I = relFrobenius p t (Pi.single I c) := fun I c => by
    classical
    rw [relFrobenius, Finset.sum_eq_single I (fun b _ hb => by simp [Pi.single_eq_of_ne hb, hp.out.ne_zero]) (by simp)]
    simp
  have hmono : ∀ I : Fin d → Fin p, ∃ w, ((NilpotentLifting.monomial t I : A) : L) ∈ G.pc w := fun I => by
    have : ((NilpotentLifting.monomial t I : A) : L) = ∏ i, (t i : L) ^ (I i : ℕ) := by simp [NilpotentLifting.monomial]
    rw [this]
    exact exists_prod_mem_piece G _ _ fun i => (ht i).elim fun w hw => ⟨_, pow_mem_piece_nsmul G hw _⟩
  have hrel : ∀ c, relFrobenius p t c ∈ ⨆ w, N w := fun c => by
    refine AddSubgroup.sum_mem _ fun I _ => ?_
    obtain ⟨w₀, hw₀⟩ := hmono I
    refine isHomogeneous_induction_on hA (fun c => c ^ p * NilpotentLifting.monomial t I ∈ ⨆ w, N w)
      (fun w c hc => AddSubgroup.mem_iSup_of_mem (p • w + w₀) ⟨G.mul _ _ _ _ (pow_mem_piece_nsmul G hc p) hw₀, _, hsingle I c⟩)
      (by simp [hp.out.ne_zero]) (fun a b ha hb => ?_) (c I)
    show (a + b) ^ p * _ ∈ _
    rw [add_pow_char, add_mul]; exact add_mem ha hb
  have hdec : ∀ e : A, ∃ e₀ : A, (e₀ : L) ∈ G.pc (-dπ) ∧ ∀ (v : Fin j → ℤ) (y : A), (y : L) ∈ G.pc v →
      (((π * (e - e₀)) ^ p * y : A) : L) ∈ ⨆ (w) (_ : w ≠ v), G.pc w := by
    refine isHomogeneous_induction_on hA _ (fun w e he => ?_) ⟨0, zero_mem _, fun v y _ => by simp [hp.out.ne_zero]⟩ ?_
    · by_cases ew : w = -dπ
      · subst ew; exact ⟨e, he, fun v y _ => by simp [hp.out.ne_zero]⟩
      · refine ⟨0, zero_mem _, fun v y hy => ?_⟩
        rw [sub_zero]
        refine Submodule.mem_iSup_of_mem (p • (dπ + w) + v) (Submodule.mem_iSup_of_mem (fun hh => ew ?_)
          (G.mul _ _ _ _ (pow_mem_piece_nsmul G (G.mul _ _ _ _ hπ he) p) hy))
        have h1 : p • (dπ + w) = 0 := by simpa using hh
        exact eq_neg_of_add_eq_zero_right ((smul_eq_zero.1 h1).resolve_left hp.out.ne_zero)
    · rintro a b ⟨a₀, ha, H⟩ ⟨b₀, hb, H'⟩
      refine ⟨a₀ + b₀, add_mem ha hb, fun v y hy => ?_⟩
      rw [show π * (a + b - (a₀ + b₀)) = π * (a - a₀) + π * (b - b₀) by ring, add_pow_char, add_mul]
      exact add_mem (H v y hy) (H' v y hy)
  obtain ⟨e₀, he₀, H⟩ := hdec e
  have hf : ((1 + π * e₀ : A) : L) ∈ G.pc 0 := add_mem G.one (by simpa using G.mul _ _ _ _ hπ he₀)
  refine ⟨e₀, hf, isHomogeneous_induction_on hA _ (fun v y hy => ?_) ⟨0, by simp [relFrobenius, hp.out.ne_zero]⟩ ?_⟩
  · obtain ⟨c, hc⟩ := h y
    refine (mem_of_sub_mem_iSup_piece_ne N (fun w a ha => ha.1) (hc ▸ hrel c) (l := v) (a := (1 + π * e₀) ^ p * y)
      (by simpa using G.mul _ _ _ _ (pow_mem_piece_nsmul G hf p) hy) ?_).2
    rw [show 1 + π * e = (1 + π * e₀) + π * (e - e₀) by ring, add_pow_char, add_mul, add_sub_cancel_left]
    exact H v y hy
  · rintro a b ⟨c, hc⟩ ⟨c', hc'⟩
    exact ⟨fun I => c I + c' I, by rw [mul_add, hc, hc', FrobeniusIdealRefinement.relFrobenius_add hp.out h0]⟩

theorem isPBasisOfRing_algebraMap_of_isLocalizationAway {R R' : Type u} [CommRing R] [CommRing R'] [CharP R' p] [Algebra R R'] (b f : R)
    [IsLocalization.Away b R'] (hinj : Function.Injective (algebraMap R R')) (hf : IsUnit (algebraMap R R' f)) {d : ℕ}
    (t : Fin d → R) (hs : ∀ a : R, ∃ c, f ^ p * a = relFrobenius p t c) (hi : ∀ c, relFrobenius p t c = 0 → c = 0) :
    IsPBasisOfRing p (fun i => algebraMap R R' (t i)) := by
  have h0 : (p : R') = 0 := CharP.cast_eq_zero R' p
  obtain ⟨bi, hbi⟩ := (IsLocalization.Away.algebraMap_isUnit (S := R') b).exists_right_inv
  obtain ⟨fi, hfi⟩ := hf.exists_right_inv
  have hi' : ∀ c, relFrobenius p (fun i => algebraMap R R' (t i)) c = 0 → c = 0 := by
    intro c hc
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers b) c
    choose c₀ hc₀ using hn
    have e : (fun I => algebraMap R R' (c₀ I)) = fun I => algebraMap R R' b ^ n * c I := funext fun I => by
      rw [hc₀ I, Algebra.smul_def, map_pow]
    have h1 : relFrobenius p t c₀ = 0 := hinj (by rw [← FrobeniusIdealRefinement.relFrobenius_map, e, FrobeniusIdealRefinement.relFrobenius_const_mul, hc, mul_zero, map_zero])
    funext I
    have h2 := congrFun e I
    rw [hi c₀ h1] at h2
    have h3 : bi ^ n * algebraMap R R' b ^ n = 1 := by rw [← mul_pow, mul_comm, hbi, one_pow]
    rw [Pi.zero_apply, map_zero] at h2
    rw [← one_mul (c I), ← h3, mul_assoc, ← h2, mul_zero, Pi.zero_apply]
  intro z
  obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers b) z
  simp only [map_pow] at hz
  obtain ⟨c, hc⟩ := hs (a * b ^ (n * (p - 1)))
  have e : z = relFrobenius p (fun i => algebraMap R R' (t i)) fun I => (fi * bi ^ n) * algebraMap R R' (c I) := by
    rw [FrobeniusIdealRefinement.relFrobenius_const_mul, FrobeniusIdealRefinement.relFrobenius_map, ← hc, map_mul, map_mul, map_pow, map_pow, ← hz]
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_one_of_ne_zero hp.out.ne_zero
    have e1 : (algebraMap R R' f * fi) ^ p = 1 := by rw [hfi, one_pow]
    have e2 : (algebraMap R R' b * bi) ^ (n * p) = 1 := by rw [hbi, one_pow]
    have e3 : algebraMap R R' b ^ n * algebraMap R R' b ^ (n * (p - 1)) = algebraMap R R' b ^ (n * p) := by
      rw [← pow_add]; congr 1; rw [hq, Nat.add_sub_cancel]; ring
    calc z = z * (algebraMap R R' f * fi) ^ p * (algebraMap R R' b * bi) ^ (n * p) := by rw [e1, e2, mul_one, mul_one]
      _ = _ := by rw [mul_pow, mul_pow, ← e3, mul_pow, ← pow_mul]; ring
  refine ⟨_, e, fun c' hc' => ?_⟩
  have := hi' (fun I => c' I - (fi * bi ^ n) * algebraMap R R' (c I)) (by
    rw [FrobeniusIdealRefinement.relFrobenius_sub hp.out h0, ← e]; exact sub_eq_zero.2 hc'.symm)
  exact funext fun I => sub_eq_zero.1 (congrFun this I)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart

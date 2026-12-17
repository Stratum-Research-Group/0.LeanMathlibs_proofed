import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.ReductionArithmetic

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

section
variable {p : ℕ} [Fact p.Prime] {e : ℝ} {R R' : Type u} [CommRing R] [CommRing R']

noncomputable def mapWittCoeff (f : R →+* R') (α : WittHahnSeries p R) : WittHahnSeries p R' :=
  α.map ((WittVector.map f : WittVector p R →+* WittVector p R') : WittVector p R →ₙ+* WittVector p R')

theorem coeff_mapWittCoeff (f : R →+* R') (α : WittHahnSeries p R) (g : ℝ) : (mapWittCoeff f α).coeff g = WittVector.map f (α.coeff g) := rfl

theorem mapWittCoeff_add (f : R →+* R') (α β : WittHahnSeries p R) : mapWittCoeff f (α + β) = mapWittCoeff f α + mapWittCoeff f β := by
  apply HahnSeries.ext
  funext g
  show WittVector.map f (α.coeff g + β.coeff g) = WittVector.map f (α.coeff g) + WittVector.map f (β.coeff g)
  rw [map_add]

theorem mapWittCoeff_sub (f : R →+* R') (α β : WittHahnSeries p R) : mapWittCoeff f (α - β) = mapWittCoeff f α - mapWittCoeff f β := by
  apply HahnSeries.ext
  funext g
  show WittVector.map f ((α - β).coeff g) = (mapWittCoeff f α - mapWittCoeff f β).coeff g
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sub, map_sub]
  rfl

theorem mapWittCoeff_mul (f : R →+* R') (α β : WittHahnSeries p R) : mapWittCoeff f (α * β) = mapWittCoeff f α * mapWittCoeff f β :=
  HahnSeries.map_mul _

theorem mapWittCoeff_one (f : R →+* R') : mapWittCoeff f (1 : WittHahnSeries p R) = 1 := by
  apply HahnSeries.ext
  funext g
  show WittVector.map f ((1 : WittHahnSeries p R).coeff g) = (1 : WittHahnSeries p R').coeff g
  rw [HahnSeries.coeff_one, HahnSeries.coeff_one]
  split_ifs <;> simp

theorem mapWittCoeff_teichmullerSeries (f : R →+* R') (x : TeichmullerSeries p e R) : mapWittCoeff f (teichmullerSeries x) = teichmullerSeries (map f x) := by
  apply HahnSeries.ext
  funext g
  exact WittVector.map_teichmuller p f (x.coeff g)

theorem eq_zero_of_p_pow_mul_eq_zero [CharP R' p] [PerfectRing R' p] (hW : WittVectorPRegularAndDvdIff.{u}) (k : ℕ) (w : WittVector p R')
    (h : (p : WittVector p R') ^ k * w = 0) : w = 0 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ', mul_assoc] at h
    exact ih ((hW p R' _).1 h)

theorem MemNullIdeal.mapWittCoeff [CharP R' p] [PerfectRing R' p] (hW : WittVectorPRegularAndDvdIff.{u}) (he : 0 < e) (f : R →+* R') {α : WittHahnSeries p R} (hα : MemNullIdeal e α) :
    MemNullIdeal e (Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.mapWittCoeff f α) := by
  intro g h0 M
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ n : ℕ, k < n → α.coeff (g - n * e) = 0 := by
    refine ⟨⌈(g - α.order) / e⌉₊, fun n hn => ?_⟩
    have h1 : (g - α.order) / e < n := Nat.lt_of_ceil_lt hn
    rw [div_lt_iff₀ he] at h1
    exact HahnSeries.coeff_eq_zero_of_lt_order (by linarith)
  have sh : ∀ n m : ℕ, g - (n : ℝ) * e - (m : ℝ) * e = g - ((n + m : ℕ) : ℝ) * e := by
    intro n m; push_cast; ring
  have h1 := hα (g - k * e) (fun n hn => by rw [sh]; exact hk _ (by omega)) (k + M)
  have h2 := map_dvd (WittVector.map f) h1
  rw [map_pow, map_natCast, map_sum, Finset.sum_range_add] at h2
  have z1 : ∑ n ∈ Finset.range k, WittVector.map f (α.coeff (g - k * e + n * e) * (p : WittVector p R) ^ n) = 0 :=
    Finset.sum_eq_zero (fun n hn => by
      have hn' := Finset.mem_range.1 hn
      have hh : g - (k : ℝ) * e + (n : ℝ) * e = g - ((k - n : ℕ) : ℝ) * e := by
        rw [Nat.cast_sub hn'.le]; ring
      have h3 : WittVector.map f (α.coeff (g - ((k - n : ℕ) : ℝ) * e)) = 0 := h0 (k - n) (by omega)
      rw [map_mul, hh, h3, zero_mul])
  have z2 : ∑ m ∈ Finset.range M, WittVector.map f (α.coeff (g - k * e + ((k + m : ℕ) : ℝ) * e) * (p : WittVector p R) ^ (k + m))
      = (p : WittVector p R') ^ k * ∑ m ∈ Finset.range M, (Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.mapWittCoeff f α).coeff (g + m * e) * (p : WittVector p R') ^ m := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    have hh : g - (k : ℝ) * e + ((k + m : ℕ) : ℝ) * e = g + (m : ℝ) * e := by push_cast; ring
    rw [hh, map_mul, map_pow, map_natCast, pow_add, coeff_mapWittCoeff]
    ring
  rw [z1, zero_add, z2, pow_add] at h2
  obtain ⟨c, hc⟩ := h2
  refine ⟨c, ?_⟩
  have h4 : (p : WittVector p R') ^ k *
      (∑ m ∈ Finset.range M, (Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.mapWittCoeff f α).coeff (g + m * e) * (p : WittVector p R') ^ m - (p : WittVector p R') ^ M * c) = 0 := by
    rw [mul_sub, hc]; ring
  exact sub_eq_zero.1 (eq_zero_of_p_pow_mul_eq_zero hW k _ h4)

variable [CharP R p] [PerfectRing R p] [CharP R' p] [PerfectRing R' p] [RingModel p e R] [RingModel p e R']

theorem map_reduce (hW : WittVectorPRegularAndDvdIff.{u}) (he : 0 < e) (f : R →+* R') (α : WittHahnSeries p R) :
    map f (RingModel.red (e := e) α) = RingModel.red (e := e) (mapWittCoeff f α) := by
  have h := MemNullIdeal.mapWittCoeff hW he f (memNullIdeal_sub_teichmullerSeries_reduce (e := e) α)
  rw [mapWittCoeff_sub, mapWittCoeff_teichmullerSeries] at h
  have h2 := (RingModel.ker_red _).2 h
  rw [map_sub, RingModel.red_teichmullerSeries, sub_eq_zero] at h2
  exact h2.symm

end

theorem mapIsRingHom_of_wittVectorPRegular (hW : WittVectorPRegularAndDvdIff.{u}) : MapIsRingHom.{u} := by
  intro p _ e he R R' _ _ _ _ _ _ _ _ f
  refine ⟨fun x y => ?_, fun x y => ?_, ?_, ?_⟩
  · rw [add_eq_reduce x y, map_reduce hW he, mapWittCoeff_add, mapWittCoeff_teichmullerSeries, mapWittCoeff_teichmullerSeries, ← add_eq_reduce]
  · rw [mul_eq_reduce x y, map_reduce hW he, mapWittCoeff_mul, mapWittCoeff_teichmullerSeries, mapWittCoeff_teichmullerSeries, ← mul_eq_reduce]
  · have h1 : (1 : TeichmullerSeries p e R) = RingModel.red (e := e) (1 : WittHahnSeries p R) := (map_one _).symm
    rw [h1, map_reduce hW he, mapWittCoeff_one, map_one]
  · rw [zero_eq_zeroSeries, zero_eq_zeroSeries]
    exact ext fun g => map_zero f

theorem map_injective_of_injective : MapInjectiveOfInjective.{u} := by
  intro p e R R' _ _ f hf
  refine ⟨fun x y hxy => ext fun g => hf ?_, fun y => ⟨?_, fun hy => ?_⟩⟩
  · have := congrArg (fun z => z.coeff g) hxy
    exact this
  · rintro ⟨x, rfl⟩ g
    exact ⟨x.coeff g, rfl⟩
  · choose c hc using hy
    have hs : (Function.support c).IsWF := y.isWF_support.mono (fun g hg h0 => hg (hf (by
      rw [hc g, map_zero]; exact h0)))
    exact ⟨mk c hs, ext fun g => hc g⟩

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion

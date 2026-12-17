import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularLocusOpen
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularQuotientSpanImage
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RegularLocusOpen
universe u

open IsLocalRing

def MemLocalizedIdeal {C : Type u} [CommRing C] (Q I : Ideal C) (a : C) : Prop := ∃ g ∉ Q, g * a ∈ I

theorem algebraMap_mem_map_iff_memLocalizedIdeal {C L : Type u} [CommRing C] [CommRing L] [Algebra C L] (Q : Ideal C) [Q.IsPrime]
    [IsLocalization.AtPrime L Q] (I : Ideal C) (a : C) :
    algebraMap C L a ∈ I.map (algebraMap C L) ↔ MemLocalizedIdeal Q I a := by
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl L]
  rfl

theorem isDomain_quotient_map_iff {C L : Type u} [CommRing C] [CommRing L] [Algebra C L] (Q : Ideal C) [hQ : Q.IsPrime]
    [IsLocalization.AtPrime L Q] (I : Ideal C) (hIQ : I ≤ Q) :
    IsDomain (L ⧸ I.map (algebraMap C L)) ↔ ∀ a b : C, MemLocalizedIdeal Q I (a * b) → MemLocalizedIdeal Q I a ∨ MemLocalizedIdeal Q I b := by
  rw [Ideal.Quotient.isDomain_iff_prime]
  have memL := fun a => algebraMap_mem_map_iff_memLocalizedIdeal (L := L) Q I a
  constructor
  · intro hp a b h
    rw [← memL, map_mul] at h
    rcases hp.mem_or_mem h with h | h
    · exact Or.inl ((memL a).1 h)
    · exact Or.inr ((memL b).1 h)
  · intro hd
    refine ⟨fun htop => ?_, fun {x y} hxy => ?_⟩
    · have h1 : algebraMap C L 1 ∈ I.map (algebraMap C L) := by rw [map_one, htop]; trivial
      obtain ⟨g, hg, hgI⟩ := (memL 1).1 h1
      exact hg (by simpa using hIQ hgI)
    · obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj Q.primeCompl x
      obtain ⟨⟨b, t⟩, ht⟩ := IsLocalization.surj Q.primeCompl y
      have hab : algebraMap C L (a * b) ∈ I.map (algebraMap C L) := by
        rw [map_mul, ← hs, ← ht]
        have : x * algebraMap C L s * (y * algebraMap C L t)
            = (x * y) * (algebraMap C L s * algebraMap C L t) := by ring
        rw [this]; exact Ideal.mul_mem_right _ _ hxy
      have hu : ∀ (v : L) (m : Q.primeCompl) (c : C), v * algebraMap C L m = algebraMap C L c →
          algebraMap C L c ∈ I.map (algebraMap C L) → v ∈ I.map (algebraMap C L) := by
        intro v m c e hc
        obtain ⟨u, hu⟩ := IsLocalization.map_units L m
        have : v = algebraMap C L c * ↑u⁻¹ := by
          rw [← e, ← hu, mul_assoc, Units.mul_inv, mul_one]
        rw [this]; exact Ideal.mul_mem_right _ _ hc
      rcases hd a b ((memL _).1 hab) with h | h
      · exact Or.inl (hu x s a hs ((memL a).2 h))
      · exact Or.inr (hu y t b ht ((memL b).2 h))

theorem exists_notMem_forall_memLocalizedIdeal_iff {C : Type u} [CommRing C] [IsNoetherianRing C] (I P : Ideal C) [hP : P.IsPrime]
    (hdom : ∀ a b : C, MemLocalizedIdeal P I (a * b) → MemLocalizedIdeal P I a ∨ MemLocalizedIdeal P I b) :
    ∃ f ∉ P, ∀ Q : Ideal C, Q.IsPrime → I ≤ Q → f ∉ Q → ∀ a : C, MemLocalizedIdeal Q I a ↔ MemLocalizedIdeal P I a := by
  classical
  let N : Ideal C := (I.map (algebraMap C (Localization.AtPrime P))).comap (algebraMap C _)
  have hN : ∀ a, a ∈ N ↔ MemLocalizedIdeal P I a := fun a => by
    rw [Ideal.mem_comap]; exact algebraMap_mem_map_iff_memLocalizedIdeal (L := Localization.AtPrime P) P I a
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian N : N.FG)
  have hGN : ∀ n ∈ G, MemLocalizedIdeal P I n := fun n hn => (hN n).1 (hG ▸ Ideal.subset_span hn)
  choose! g hgP hgI using hGN
  have h1P : (1 : C) ∉ P := fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h)
  refine ⟨∏ n ∈ G, g n, ?_, ?_⟩
  · intro h
    obtain ⟨n, hn, h⟩ := (hP.prod_mem_iff).1 h
    exact hgP n hn h
  · have hfN : ∀ a ∈ N, (∏ n ∈ G, g n) * a ∈ I := by
      intro a ha
      rw [← hG] at ha
      induction ha using Submodule.span_induction with
      | mem x hx =>
        rw [← Finset.mul_prod_erase G g hx, mul_comm (g x), mul_assoc]
        exact I.mul_mem_left _ (hgI x hx)
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add]; exact I.add_mem hx hy
      | smul c x _ hx => rw [smul_eq_mul, mul_left_comm]; exact I.mul_mem_left _ hx
    intro Q hQ hIQ hfQ a
    constructor
    · rintro ⟨h, hhQ, hha⟩
      have hhN : ¬ MemLocalizedIdeal P I h := by
        intro hh
        have := hIQ (hfN h ((hN h).2 hh))
        rcases hQ.mem_or_mem this with h1 | h1
        · exact hfQ h1
        · exact hhQ h1
      rcases hdom h a ⟨1, h1P, by rw [one_mul]; exact hha⟩ with h1 | h1
      · exact absurd h1 hhN
      · exact h1
    · intro ha
      exact ⟨_, hfQ, hfN a ((hN a).2 ha)⟩

theorem isRegularLocalRing_quotient_map_iff_localization {C L : Type u} [CommRing C] [CommRing L] [Algebra C L] (Q : Ideal C) [Q.IsPrime]
    [IsLocalization.AtPrime L Q] (I : Ideal C) (Qb : Ideal (C ⧸ I)) [Qb.IsPrime]
    (hQb : Qb.comap (Ideal.Quotient.mk I) = Q) :
    IsRegularLocalRing (L ⧸ I.map (algebraMap C L)) ↔ IsRegularLocalRing (Localization.AtPrime Qb) := by
  subst hQb
  obtain ⟨e⟩ := nonempty_quotient_map_ringEquiv_localization (L := L) I Qb
  exact ⟨fun h => IsRegularLocalRing.of_ringEquiv e, fun h => IsRegularLocalRing.of_ringEquiv e.symm⟩

theorem spanImage_comp {C L : Type u} [CommRing C] [CommRing L] (φ : C →+* L) {r : ℕ} (z : Fin r → C)
    (T : Finset (Fin r)) : spanImage (φ ∘ z) T = (spanImage z T).map φ := by
  rw [spanImage_eq, spanImage_eq, Ideal.map_span, Set.image_comp]

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RegularLocusOpen

import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.AwaySubalgebras
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem unitMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : unitMonomial e (a + b) = unitMonomial e a * unitMonomial e b := by
  unfold unitMonomial
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 2; funext i; rw [Pi.add_apply, zpow_add]

theorem unitMonomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) (m : ℕ) : unitMonomial e (m • a) = unitMonomial e a ^ m := by
  induction m with
  | zero => simp [unitMonomial]
  | succ n ih => rw [succ_nsmul, unitMonomial_add, ih, pow_succ]

theorem unitMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : unitMonomial e a ≠ 0 := Units.ne_zero _

theorem mem_radicalIn_of_mem {R : Subalgebra k K} {X : Set K} {f : K} (hX : X ⊆ R) (hf : f ∈ X) : f ∈ radicalIn R X :=
  ⟨hX hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩

theorem radicalIn_spanIn_singleton (R : Subalgebra k K) (g : K) : radicalIn R (spanIn R {g}) = radicalIn R {g} := by
  unfold radicalIn; rw [spanIn_spanIn]

theorem exists_isInterior_radicalIn_eq_unitMonomial {π : IdealSheaf k K} {R : Subalgebra k K} (C : LogCoordinates R (π R)) (hsub : π R ⊆ R) {p : K}
    (hp : p ∈ π R) (hp0 : p ≠ 0) :
    ∃ α : Fin C.r → ℤ, IsInterior C.Q α ∧ radicalIn R (π R) = radicalIn R {unitMonomial C.e α} ∧
      (IsPrincipalAt π R → π R = spanIn R {unitMonomial C.e α}) := by
  obtain ⟨a₀, ha₀, hint, hrad⟩ := C.bdry
  by_cases hP : IsPrincipalAt π R
  · obtain ⟨g, hg⟩ := hP
    have hgπ : g ∈ π R := (Set.ext_iff.1 hg g).2 (Submodule.subset_span rfl)
    have hgR : g ∈ R := hsub hgπ
    have hg0 : g ≠ 0 := by
      rintro rfl
      have : p ∈ spanIn R {(0 : K)} := (Set.ext_iff.1 hg p).1 hp
      rw [mem_spanIn_singleton_iff] at this
      obtain ⟨r, hr⟩ := this
      exact hp0 (by rw [← hr, mul_zero])
    have hπg : π R ⊆ radicalIn R {g} := fun f hf => ⟨hsub hf, 1, by rw [pow_one]; exact (Set.ext_iff.1 hg f).1 hf⟩
    obtain ⟨α', hα'Q, u, hu, hgu⟩ := C.mono g hgR hg0 hπg
    have hgu' : g = u * unitMonomial C.e α' := hgu
    have hπe : π R = spanIn R {unitMonomial C.e α'} := by
      refine hg.trans ?_
      rw [hgu']
      ext f
      rw [mem_spanIn_singleton_iff, mem_spanIn_singleton_iff]
      constructor
      · rintro ⟨r, rfl⟩; exact ⟨r * ⟨u, hu.1⟩, by push_cast; ring⟩
      · rintro ⟨r, rfl⟩
        refine ⟨r * ⟨u⁻¹, hu.2.2⟩, ?_⟩
        push_cast
        field_simp [hu.2.1]
    refine ⟨α', ⟨hα'Q, ?_⟩, (congrArg (radicalIn R) hπe).trans (radicalIn_spanIn_singleton R _), fun _ => hπe⟩
    have heπ : unitMonomial C.e α' ∈ π R := (Set.ext_iff.1 hπe _).2 (Submodule.subset_span rfl)
    have : unitMonomial C.e α' ∈ radicalIn R {((∏ i, C.e i ^ a₀ i : Kˣ) : K)} := by
      rw [← hrad]; exact mem_radicalIn_of_mem hsub heπ
    obtain ⟨-, m, hm⟩ := this
    obtain ⟨h, hh⟩ := mem_spanIn_singleton_iff.1 hm
    have hh' : (h : K) * unitMonomial C.e a₀ = unitMonomial C.e α' ^ m := hh
    have hh0 : (h : K) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hh; exact pow_ne_zero m (unitMonomial_ne_zero C.e α') hh.symm
    have hπh : π R ⊆ radicalIn R {(h : K)} := by
      intro f hf
      have hf := (Set.ext_iff.1 hπe f).1 hf
      rw [mem_spanIn_singleton_iff] at hf
      obtain ⟨r, rfl⟩ := hf
      refine ⟨R.mul_mem r.2 (C.mem α' hα'Q), m, mem_spanIn_singleton_iff.2 ⟨r ^ m * ⟨unitMonomial C.e a₀, C.mem a₀ ha₀⟩, ?_⟩⟩
      push_cast
      rw [mul_pow, ← hh']; ring
    obtain ⟨b, hbQ, u', hu', hhu⟩ := C.mono h h.2 hh0 hπh
    have hinj := C.inj (m • α') (C.Q.nsmul_mem hα'Q m) (a₀ + b) (C.Q.add_mem ha₀ hbQ) u' hu' (by
      have hhu' : (h : K) = u' * unitMonomial C.e b := hhu
      show unitMonomial C.e (m • α') = u' * unitMonomial C.e (a₀ + b)
      rw [unitMonomial_nsmul, unitMonomial_add, ← hh', hhu']; ring)
    intro a ha
    obtain ⟨n, hn⟩ := hint a ha
    refine ⟨n * m, ?_⟩
    have : (n * m) • α' - a = n • b + (n • a₀ - a) := by
      rw [mul_comm, mul_nsmul, hinj, smul_add]; abel
    rw [this]
    exact C.Q.add_mem (C.Q.nsmul_mem hbQ n) hn
  · exact ⟨a₀, ⟨ha₀, hint⟩, hrad, fun h => absurd h hP⟩

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary

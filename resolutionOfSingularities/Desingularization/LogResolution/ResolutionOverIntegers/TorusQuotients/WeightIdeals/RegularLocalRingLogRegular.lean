import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightIdealProduct
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.PolynomialLocalization
open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogRegularityOfRegularLocalRing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isUnitIn_iff_isUnit_mk {R : Subalgebra k K} {f : K} (hf : f ∈ R) : IsUnitIn R f ↔ IsUnit (⟨f, hf⟩ : R) := by
  constructor
  · rintro ⟨-, h0, hinv⟩
    exact ⟨⟨⟨f, hf⟩, ⟨f⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ h0), Subtype.ext (inv_mul_cancel₀ h0)⟩, rfl⟩
  · rintro ⟨u, hu⟩
    have h1 : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := u.mul_inv
    rw [hu] at h1
    have h1' : f * (((u⁻¹ : Rˣ) : R) : K) = 1 := congrArg Subtype.val h1
    refine ⟨hf, left_ne_zero_of_mul_eq_one h1', ?_⟩
    rw [← eq_inv_of_mul_eq_one_right h1']
    exact ((u⁻¹ : Rˣ) : R).2

theorem isUnitIn_of_one_mem_spanIn {R : Subalgebra k K} {m : K} (hm : m ∈ R) (h : (1 : K) ∈ spanIn R {m}) : IsUnitIn R m := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
  have ha' : (a : K) * m = 1 := ha
  refine ⟨hm, right_ne_zero_of_mul_eq_one ha', ?_⟩
  rw [← eq_inv_of_mul_eq_one_left ha']
  exact a.2

theorem radicalIn_of_one_mem {R : Subalgebra k K} {S : Set K} (h : (1 : K) ∈ S) : radicalIn R S = (R : Set K) := by
  ext f
  refine ⟨fun hf => hf.1, fun hf => ⟨hf, 1, ?_⟩⟩
  have := Submodule.smul_mem (Submodule.span R S) (⟨f, hf⟩ : R)
    (Submodule.subset_span h : (1 : K) ∈ Submodule.span R S)
  rw [pow_one]
  rwa [show (⟨f, hf⟩ : R) • (1 : K) = f from mul_one f] at this

theorem nonempty_logCoordinates_of_one_mem {R : Subalgebra k K} {πR : Set K} {c : ℕ} (y : Fin c → K) (hy : ∀ i, y i ∈ R)
    (hmax : nonUnitsIn R = spanIn R (Set.range y)) (hdim : ringKrullDim R = (c : WithBot ℕ∞)) (h1 : (1 : K) ∈ πR) :
    Nonempty (LogCoordinates R πR) := by
  have hsub : ∀ a : Fin 0 → ℤ, a = 0 := fun a => funext fun i => i.elim0
  have hE : ∀ (e : Fin 0 → Kˣ) (a : Fin 0 → ℤ), ((∏ i, e i ^ a i : Kˣ) : K) = 1 := by
    intro e a; simp
  have hS : ∀ e : Fin 0 → Kˣ, {f : K | ∃ a ∈ (⊤ : AddSubmonoid (Fin 0 → ℤ)), a ≠ 0 ∧
      f = ((∏ i, e i ^ a i : Kˣ) : K)} = ∅ :=
    fun e => Set.eq_empty_iff_forall_notMem.2 fun f ⟨a, _, hne, _⟩ => hne (hsub a)
  have hI : ∀ e : Fin 0 → Kˣ, nonUnitMonomialIdeal R e ⊤ = ⊥ := fun e => by
    unfold nonUnitMonomialIdeal
    rw [Ideal.span_eq_bot]
    rintro x ⟨a, -, hne, -⟩
    exact absurd (hsub a) hne
  refine ⟨
    { r := 0
      c := c
      e := Fin.elim0
      Q := ⊤
      y := y
      fg := (AddSubmonoid.fg_iff _).2 ⟨∅, eq_top_iff.2 fun a _ => by rw [hsub a]; exact zero_mem _, Set.finite_empty⟩
      sat := fun _ _ _ _ => trivial
      gen := eq_top_iff.2 fun a _ => by rw [hsub a]; exact zero_mem _
      mem := fun a _ => by rw [hE]; exact one_mem _
      yR := hy
      maxl := by rw [hS, Set.empty_union]; exact hmax
      dimq := by rw [hI, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R)]; exact hdim
      dim := by rw [zero_add]; exact hdim
      mono := ?_
      inj := fun a _ b _ _ _ _ => (hsub a).trans (hsub b).symm
      bdry := ⟨0, trivial, fun _ _ => ⟨0, trivial⟩, ?_⟩ }⟩
  · intro m hm _ hsub'
    obtain ⟨-, n, hn⟩ := hsub' h1
    rw [one_pow] at hn
    exact ⟨0, trivial, m, isUnitIn_of_one_mem_spanIn hm hn, by rw [hE, mul_one]⟩
  · rw [hE, radicalIn_of_one_mem h1, radicalIn_of_one_mem (Set.mem_singleton 1)]

theorem exists_regularSystemOfParameters (R : Subalgebra k K) [IsRegularLocalRing R] :
    ∃ (m : ℕ) (z : Fin m → R), Ideal.span (Set.range z) = IsLocalRing.maximalIdeal R ∧
      ringKrullDim R = m := by
  obtain ⟨s, hs, hspan⟩ :=
    (IsNoetherian.noetherian (IsLocalRing.maximalIdeal R)).exists_span_finset_card_eq_spanFinrank
  refine ⟨s.card, fun i => (s.equivFin.symm i : R), ?_, ?_⟩
  · have e : Set.range (fun i => (s.equivFin.symm i : R)) = (s : Set R) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact (s.equivFin.symm i).2
      · intro hx
        exact ⟨s.equivFin ⟨x, hx⟩, by simp⟩
    rw [e]
    exact hspan
  · rw [hs]
    exact (IsRegularLocalRing.spanFinrank_maximalIdeal).symm

theorem nonUnitsIn_eq_spanIn (R : Subalgebra k K) [IsLocalRing R] {m : ℕ} (z : Fin m → R)
    (hz : Ideal.span (Set.range z) = IsLocalRing.maximalIdeal R) :
    nonUnitsIn R = spanIn R (Set.range fun i => (z i : K)) := by
  have e : Set.range (fun i => (z i : K)) = Algebra.linearMap R K '' Set.range z := by
    rw [← Set.range_comp]; rfl
  unfold spanIn
  rw [e, Submodule.span_image]
  ext f
  simp only [SetLike.mem_coe, Submodule.mem_map]
  constructor
  · rintro ⟨hf, hnu⟩
    refine ⟨⟨f, hf⟩, ?_, rfl⟩
    change _ ∈ Ideal.span _
    rw [hz, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact fun h => hnu ((isUnitIn_iff_isUnit_mk hf).2 h)
  · rintro ⟨a, ha, rfl⟩
    change a ∈ Ideal.span _ at ha
    rw [hz, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha
    exact ⟨a.2, fun hu => ha ((isUnitIn_iff_isUnit_mk a.2).1 hu)⟩

theorem isLogRegular_of_isRegularLocalRing (π : IdealSheaf k K) (R : Subalgebra k K) [IsRegularLocalRing R] (h1 : (1 : K) ∈ π R) :
    IsLogRegular π R := by
  obtain ⟨m, z, hz, hd⟩ := exists_regularSystemOfParameters R
  exact nonempty_logCoordinates_of_one_mem (fun i => (z i : K)) (fun i => (z i).2) (nonUnitsIn_eq_spanIn R z hz) hd h1
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogRegularityOfRegularLocalRing

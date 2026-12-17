import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.ColonIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.GenerizationMap
section

universe u

section

variable {S T : Type u} [CommRing S] [CommRing T]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.associatesMap (φ : S →+* T) : Associates S →* Associates T where
  toFun := Quotient.map' φ fun _ _ h => h.map φ
  map_one' := by
    change Associates.mk (φ 1) = 1
    rw [map_one, Associates.mk_one]
  map_mul' := by
    rintro ⟨a⟩ ⟨b⟩
    change Associates.mk (φ (a * b)) = Associates.mk (φ a) * Associates.mk (φ b)
    rw [map_mul, Associates.mk_mul_mk]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.associatesMap_mk (φ : S →+* T) (a : S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.associatesMap φ (Associates.mk a) = Associates.mk (φ a) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.map_mem_logMonoid (φ : S →+* T) {f a : S} (h : a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.logMonoid f) : φ a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.logMonoid (φ f) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by simpa using map_dvd φ hn⟩

end

variable {A : Type u} [CommRing A]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.generizationMap {P p : Ideal A} [P.IsPrime] [p.IsPrime] (R0 R1 : Type u) [CommRing R0] [CommRing R1]
    [Algebra A R0] [Algebra A R1] [IsLocalization.AtPrime R0 P] [IsLocalization.AtPrime R1 p] (h : P ≤ p) :
    R1 →+* R0 :=
  IsLocalization.map (M := p.primeCompl) (T := P.primeCompl) R0 (RingHom.id A) (fun _ hx hxP => hx (h hxP))

section

variable {P p : Ideal A} [P.IsPrime] [p.IsPrime] (R0 R1 : Type u) [CommRing R0] [CommRing R1]
    [Algebra A R0] [Algebra A R1] [IsLocalization.AtPrime R0 P] [IsLocalization.AtPrime R1 p] (h : P ≤ p)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.generizationMap_algebraMap (x : A) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.generizationMap R0 R1 h (algebraMap A R1 x) = algebraMap A R0 x := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.generizationMap
  exact IsLocalization.map_eq (M := p.primeCompl) (S := R1) _ x

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.generizationMap_mk' (x : A) (s : p.primeCompl) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.generizationMap R0 R1 h (IsLocalization.mk' R1 x s) = IsLocalization.mk' R0 x (⟨s.1, fun hs => s.2 (h hs)⟩ : P.primeCompl) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.generizationMap
  exact IsLocalization.map_mk' (M := p.primeCompl) (S := R1) _ x s

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.exists_mul_eq_zero_of_generizationMap_eq_zero {u : R1} (hu : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.generizationMap R0 R1 h u = 0) : ∃ τ : A, τ ∉ P ∧ algebraMap A R1 τ * u = 0 := by
  obtain ⟨⟨β, σ⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl u
  dsimp only at hu ⊢
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.generizationMap_mk'] at hu
  obtain ⟨⟨m, hm⟩, hmβ⟩ := (IsLocalization.mk'_eq_zero_iff _ _).mp hu
  refine ⟨m, hm, ?_⟩
  rw [IsLocalization.mul_mk'_eq_mk'_of_mul, hmβ, IsLocalization.mk'_zero]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.GenerizationMap

import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.Neighborhoods
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.BasicOpenGerms
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

section
universe u

section
variable {X : Scheme.{u}}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.exists_primeCompl_mul_eq_zero_of_germ_eq_zero {U : X.Opens} (hU : IsAffineOpen U) {z : X} (hz : z ∈ U) (b : Γ(X, U))
    (hb : X.presheaf.germ U z hz b = 0) :
    ∃ w : Γ(X, U), w ∈ (hU.primeIdealOf ⟨z, hz⟩).asIdeal.primeCompl ∧ w * b = 0 := by
  letI : Algebra Γ(X, U) (X.presheaf.stalk z) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨z, hz⟩
  have := hU.isLocalization_stalk ⟨z, hz⟩
  have h0 : algebraMap Γ(X, U) (X.presheaf.stalk z) b = 0 := hb
  obtain ⟨⟨m, hm⟩, hmb⟩ := (IsLocalization.map_eq_zero_iff
    (hU.primeIdealOf ⟨z, hz⟩).asIdeal.primeCompl (X.presheaf.stalk z) b).1 h0
  exact ⟨m, hm, hmb⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.mem_basicOpen_of_mem_primeCompl {U : X.Opens} (hU : IsAffineOpen U) {z : X} (hz : z ∈ U)
    {w : Γ(X, U)}
    (hw : w ∈ (hU.primeIdealOf ⟨z, hz⟩).asIdeal.primeCompl) : z ∈ X.basicOpen w := by
  letI : Algebra Γ(X, U) (X.presheaf.stalk z) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨z, hz⟩
  have := hU.isLocalization_stalk ⟨z, hz⟩
  rw [X.mem_basicOpen w z hz]
  exact (IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk z)
    (hU.primeIdealOf ⟨z, hz⟩).asIdeal w).2 hw

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.exists_basicOpen_annihilating_germ_kernel {U : X.Opens} (hU : IsAffineOpen U) [IsNoetherianRing Γ(X, U)] {z : X}
    (hz : z ∈ U) :
    ∃ h : Γ(X, U), z ∈ X.basicOpen h ∧ ∀ b, X.presheaf.germ U z hz b = 0 → h * b = 0 := by
  classical
  set M := (hU.primeIdealOf ⟨z, hz⟩).asIdeal.primeCompl
  let I : Ideal Γ(X, U) := RingHom.ker (X.presheaf.germ U z hz).hom
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
  have hk : ∀ b ∈ s, ∃ w ∈ M, w * b = 0 := fun b hb => by
    have hbI : b ∈ I := hs ▸ Ideal.subset_span hb
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.exists_primeCompl_mul_eq_zero_of_germ_eq_zero hU hz b hbI
  choose w hwM hwb using hk
  let h : Γ(X, U) := ∏ b ∈ s.attach, w b.1 b.2
  have hM : h ∈ M := Submonoid.prod_mem _ fun b _ => hwM b.1 b.2
  refine ⟨h, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.mem_basicOpen_of_mem_primeCompl hU hz hM, fun b hb => ?_⟩
  have hbI : b ∈ Submodule.span Γ(X, U) (s : Set Γ(X, U)) := by rw [hs]; exact hb
  clear hb
  induction hbI using Submodule.span_induction with
  | mem x hx =>
    have he : h = w x hx * ∏ b ∈ s.attach.erase ⟨x, hx⟩, w b.1 b.2 :=
      (Finset.mul_prod_erase s.attach (fun b => w b.1 b.2) (Finset.mem_attach s ⟨x, hx⟩)).symm
    rw [he, mul_comm (w x hx), mul_assoc, hwb x hx, mul_zero]
  | zero => exact mul_zero h
  | add x y _ _ hx hy => rw [mul_add, hx, hy, add_zero]
  | smul c x _ hx => rw [smul_eq_mul, mul_left_comm, hx, mul_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.exists_mul_pow_eq_algebraMap_basicOpen {U : X.Opens} (hU : IsAffineOpen U) (h : Γ(X, U)) (x : Γ(X, X.basicOpen h)) :
    ∃ (b : Γ(X, U)) (n : ℕ), x * algebraMap Γ(X, U) Γ(X, X.basicOpen h) (h ^ n) =
      algebraMap Γ(X, U) Γ(X, X.basicOpen h) b := by
  have := hU.isLocalization_basicOpen h
  obtain ⟨⟨b, ⟨m, n, rfl⟩⟩, hx⟩ := IsLocalization.surj (Submonoid.powers h) x
  exact ⟨b, n, hx⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.isUnit_algebraMap_basicOpen {U : X.Opens} (hU : IsAffineOpen U) (h : Γ(X, U)) :
    IsUnit (algebraMap Γ(X, U) Γ(X, X.basicOpen h) h) := by
  have := hU.isLocalization_basicOpen h
  exact IsLocalization.map_units Γ(X, X.basicOpen h)
    (⟨h, Submonoid.mem_powers h⟩ : Submonoid.powers h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.germ_basicOpen_algebraMap {U : X.Opens} (h : Γ(X, U)) {z : X} (hz : z ∈ X.basicOpen h) (b : Γ(X, U)) :
    X.presheaf.germ (X.basicOpen h) z hz (algebraMap Γ(X, U) Γ(X, X.basicOpen h) b) =
      X.presheaf.germ U z (X.basicOpen_le h hz) b :=
  X.presheaf.germ_res_apply (homOfLE (X.basicOpen_le h)) z hz b

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.germ_basicOpen_injective {U : X.Opens} (hU : IsAffineOpen U) (h : Γ(X, U)) {z : X}
    (hz : z ∈ X.basicOpen h)
    (hk : ∀ b, X.presheaf.germ U z (X.basicOpen_le h hz) b = 0 → h * b = 0) :
    Function.Injective (X.presheaf.germ (X.basicOpen h) z hz).hom := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨b, n, hb⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.exists_mul_pow_eq_algebraMap_basicOpen hU h x
  have h1 : X.presheaf.germ U z (X.basicOpen_le h hz) b = 0 := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.germ_basicOpen_algebraMap h hz b, ← hb]
    change (X.presheaf.germ (X.basicOpen h) z hz).hom (x * _) = 0
    rw [map_mul]; erw [hx]; rw [zero_mul]
  have h2 : algebraMap Γ(X, U) Γ(X, X.basicOpen h) b = 0 := by
    have h3 := congrArg (algebraMap Γ(X, U) Γ(X, X.basicOpen h)) (hk b h1)
    rw [map_mul, map_zero] at h3
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.isUnit_algebraMap_basicOpen hU h).mul_right_eq_zero.1 h3
  rw [h2] at hb
  have hu : IsUnit (algebraMap Γ(X, U) Γ(X, X.basicOpen h) (h ^ n)) := by
    rw [map_pow]; exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.isUnit_algebraMap_basicOpen hU h).pow n
  exact hu.mul_left_eq_zero.1 hb

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.isIntegrallyClosed_sections_of_normal_stalks {U : X.Opens} (hU : IsAffineOpen U) [IsDomain Γ(X, U)]
    (hN : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) : IsIntegrallyClosed Γ(X, U) := by
  refine IsIntegrallyClosed.of_localization_maximal fun P _ hP => ?_
  let y : PrimeSpectrum Γ(X, U) := ⟨P, hP.isPrime⟩
  have hy : hU.fromSpec y ∈ U := by
    have hr : hU.fromSpec y ∈ Set.range hU.fromSpec := ⟨y, rfl⟩
    rwa [hU.range_fromSpec] at hr
  letI : Algebra Γ(X, U) (X.presheaf.stalk (hU.fromSpec y)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨_, hy⟩
  have hL : IsLocalization P.primeCompl (X.presheaf.stalk (hU.fromSpec y)) :=
    hU.isLocalization_stalk' y hy
  have := hN (hU.fromSpec y)
  exact IsIntegrallyClosed.of_equiv
    (IsLocalization.algEquiv P.primeCompl (X.presheaf.stalk (hU.fromSpec y))
      (Localization.AtPrime P)).toRingEquiv

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.BasicOpenGerms

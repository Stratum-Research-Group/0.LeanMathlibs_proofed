import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.LogLiftConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.TiltColumns
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.mem_zeroLocus_singleton_iff {R : Type u} [CommRing R] (r : R) (x : Spec (CommRingCat.of R)) :
    x ∈ (Spec (CommRingCat.of R)).zeroLocus (U := ⊤) {(Scheme.ΓSpecIso (CommRingCat.of R)).inv r} ↔
      r ∈ (x : PrimeSpectrum R).asIdeal := by
  rw [← Set.image_singleton, Spec_zeroLocus_eq_zeroLocus]
  exact (PrimeSpectrum.mem_zeroLocus (x : PrimeSpectrum R) {r}).trans Set.singleton_subset_iff

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.defining_element_mem {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (Q : Ideal S) (hp : ((p : ℕ) : S) ∈ Q) {k : Fin n}
    (hk : k ∈ C.xs) (hx : C.coord k ∈ Q) : C.equation p ∈ Q := by
  have h1 : C.coord k ^ C.α k ∈ Q := Ideal.pow_mem_of_mem Q hx _ (C.α_pos k hk)
  have h2 : (∏ i, C.coord i ^ C.α i) ∈ Q :=
    Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem (fun i => C.coord i ^ C.α i) (Finset.mem_univ k)) h1
  exact Q.sub_mem hp (Q.mul_mem_right _ h2)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.tilt_columns_pullback : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.TiltColumnsPullback.{u} p := by
  intro s X₁ X' f₁ hf₁ χ₁ L₁ γ₁ h₁ χ'' L'' γ'' h'' Φ φq hq hc m
  obtain ⟨-, -, -, -, -, -, -, hcol₁⟩ := h₁
  obtain ⟨-, -, -, -, -, -, -, hcol''⟩ := h''
  have hset : (⋃ k ∈ L'' m, (Spec (CommRingCat.of (χ''.S ⧸ Ideal.span {χ''.C.equation p}))).zeroLocus (U := ⊤)
        {(Scheme.ΓSpecIso (CommRingCat.of (χ''.S ⧸ Ideal.span {χ''.C.equation p}))).inv (Ideal.Quotient.mk _ (χ''.C.coord k))}) =
      ⋃ l ∈ L₁ m, (Spec (CommRingCat.of (χ''.S ⧸ Ideal.span {χ''.C.equation p}))).zeroLocus (U := ⊤)
        {(Scheme.ΓSpecIso (CommRingCat.of (χ''.S ⧸ Ideal.span {χ''.C.equation p}))).inv
          (Ideal.Quotient.mk _ (Φ.Φ (χ₁.C.coord l)))} := by
    rw [← (hcol'' m).2, hf₁.1.2.2 m]
    change (χ''.c ≫ f₁).base ⁻¹' X₁.B m = _
    rw [hc]
    change (Spec.map (CommRingCat.ofHom φq)).base ⁻¹' (χ₁.c.base ⁻¹' X₁.B m) = _
    rw [(hcol₁ m).2, Set.preimage_iUnion₂]
    refine Set.iUnion₂_congr fun l _ => ?_
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.preimage_zeroLocus_spec_map]
    have e := DFunLike.congr_fun hq (χ₁.C.coord l)
    simp only [RingHom.comp_apply] at e
    rw [e]
  have step1 : ∀ Q : Ideal χ''.S, Q.IsPrime → χ''.C.equation p ∈ Q →
      ((∃ k ∈ L'' m, χ''.C.coord k ∈ Q) ↔ (∃ l ∈ L₁ m, Φ.Φ (χ₁.C.coord l) ∈ Q)) := by
    intro Q hQ hF
    obtain ⟨y, hy⟩ : (⟨Q, hQ⟩ : PrimeSpectrum χ''.S) ∈
        Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (Ideal.span {χ''.C.equation p}))) := by
      rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, PrimeSpectrum.mem_zeroLocus,
        Ideal.mk_ker]
      exact fun a ha => (Ideal.span_le.2 (Set.singleton_subset_iff.2 hF)) ha
    have hmem : ∀ a, Ideal.Quotient.mk (Ideal.span {χ''.C.equation p}) a ∈ y.asIdeal ↔ a ∈ Q := fun a => by
      have := congrArg PrimeSpectrum.asIdeal hy
      dsimp only at this
      rw [← this]; rfl
    let y' : Spec (CommRingCat.of (χ''.S ⧸ Ideal.span {χ''.C.equation p})) := y
    have hy' := Set.ext_iff.mp hset y'
    rw [Set.mem_iUnion₂, Set.mem_iUnion₂] at hy'
    simp only [exists_prop] at hy'
    have hz1 : ∀ a : χ''.S, y' ∈ (Spec (CommRingCat.of (χ''.S ⧸ Ideal.span {χ''.C.equation p}))).zeroLocus (U := ⊤)
        {(Scheme.ΓSpecIso (CommRingCat.of (χ''.S ⧸ Ideal.span {χ''.C.equation p}))).inv (Ideal.Quotient.mk _ a)} ↔ a ∈ Q :=
      fun a => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.mem_zeroLocus_singleton_iff _ y').trans (hmem a)
    exact (exists_congr fun k => and_congr_right fun _ => (hz1 _).symm).trans
      (hy'.trans (exists_congr fun l => and_congr_right fun _ => hz1 _))
  ext z
  have : (z : PrimeSpectrum (χ''.S ⧸ Ideal.span {((p : ℕ) : χ''.S)})).asIdeal.IsPrime :=
    (z : PrimeSpectrum (χ''.S ⧸ Ideal.span {((p : ℕ) : χ''.S)})).isPrime
  have hQp : (Ideal.comap (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : χ''.S)})) (z : PrimeSpectrum _).asIdeal).IsPrime :=
    Ideal.comap_isPrime _ _
  set Q := Ideal.comap (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : χ''.S)})) (z : PrimeSpectrum _).asIdeal with hQdef
  have hL : ∀ l, (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p Φ.Φ))).base z ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltCoordZeroLocus p χ₁.C l ↔ Φ.Φ (χ₁.C.coord l) ∈ Q := by
    intro l
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltCoordZeroLocus
    rw [← Set.mem_preimage, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.preimage_zeroLocus_spec_map, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.mem_zeroLocus_singleton_iff]
    rfl
  have hR : ∀ k, z ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltCoordZeroLocus p χ''.C k ↔ χ''.C.coord k ∈ Q := by
    intro k
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltCoordZeroLocus
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.mem_zeroLocus_singleton_iff]
    rfl
  have hpQ : ((p : ℕ) : χ''.S) ∈ Q := by
    show Ideal.Quotient.mk _ ((p : ℕ) : χ''.S) ∈ (z : PrimeSpectrum _).asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]
    exact zero_mem _
  simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop, hL, hR]
  constructor
  · rintro ⟨l, hl, hΦ⟩
    have hlx := (hcol₁ m).1 hl
    have hΦ' := hΦ
    rw [Φ.hx l hlx] at hΦ'
    have hprod := (hQp.mem_or_mem hΦ').resolve_right
      (fun hu => hQp.ne_top (Ideal.eq_top_of_isUnit_mem _ hu (Φ.u_unit l)))
    obtain ⟨k, -, hk⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hQp)).1 hprod
    have hak : Φ.a l k ≠ 0 := fun h0 => by
      rw [h0, pow_zero] at hk; exact hQp.ne_top ((Ideal.eq_top_iff_one _).2 hk)
    have hkx : k ∈ χ''.C.xs := by
      by_contra hn; exact hak (Φ.a_zero l k hn)
    have hxk : χ''.C.coord k ∈ Q := hQp.mem_of_pow_mem _ hk
    exact (step1 Q hQp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.defining_element_mem χ''.C Q hpQ hkx hxk)).2 ⟨l, hl, hΦ⟩
  · rintro ⟨k, hk, hxk⟩
    exact (step1 Q hQp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.defining_element_mem χ''.C Q hpQ ((hcol'' m).1 hk) hxk)).1 ⟨k, hk, hxk⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.TiltColumns

import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.FullChains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.RationalEvaluation
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.PiecewiseLinearData
universe u

section

variable {M : Type u} [CommMonoid M]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsPiecewiseLinearData (B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M) (ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone → (ℕ → ℚ) → ℚ) (F : Finset (Submonoid M) → Finset (ℕ → ℚ))
    (R : Finset (Submonoid M) → (ℕ → ℚ) → Finset (ℕ → ℚ)) : Prop :=
  ∀ s ∈ B.charts, (F s).Nonempty ∧
    (∀ t ∈ (B.cone s).positiveOrthant, ∀ l ∈ F s, ψ (B.cone s) t ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support l t) ∧
    (∀ t ∈ (B.cone s).positiveOrthant, ∃ l ∈ F s, ψ (B.cone s) t = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support l t) ∧
    ∀ l ∈ F s, (B.cone s).IsUnimodularBasis (R s l) ∧
      {t | t ∈ (B.cone s).positiveOrthant ∧ ψ (B.cone s) t = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support l t} = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan (R s l)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.exists_isPiecewiseLinearData {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M} {ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone → (ℕ → ℚ) → ℚ} (hψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.IsLocalResolution (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.atlasCones B) ψ) :
    ∃ F R, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsPiecewiseLinearData B ψ F R := by
  classical
  have h1 : ∀ s, ∃ F : Finset (ℕ → ℚ), s ∈ B.charts → (F.Nonempty ∧
      (∀ t ∈ (B.cone s).positiveOrthant, ∀ l ∈ F, ψ (B.cone s) t ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support l t) ∧
      (∀ t ∈ (B.cone s).positiveOrthant, ∃ l ∈ F, ψ (B.cone s) t = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support l t) ∧
      ∀ l ∈ F, ∃ R, (B.cone s).IsUnimodularBasis R ∧
        {t | t ∈ (B.cone s).positiveOrthant ∧ ψ (B.cone s) t = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support l t} = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan R) := by
    intro s
    by_cases hs : s ∈ B.charts
    · obtain ⟨-, -, F, hF, hinf, hR⟩ := hψ (B.cone s) ⟨s, hs, rfl⟩
      refine ⟨F, fun _ => ⟨hF, fun t ht l hl => ?_, fun t ht => ?_, hR⟩⟩
      · rw [hinf t ht]; exact Finset.inf'_le _ hl
      · obtain ⟨l, hl, he⟩ := Finset.exists_mem_eq_inf' hF (fun l => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support l t)
        exact ⟨l, hl, by rw [hinf t ht, he]⟩
    · exact ⟨∅, fun h => absurd h hs⟩
  choose F hF using h1
  have h2 : ∀ s l, ∃ R : Finset (ℕ → ℚ), s ∈ B.charts → l ∈ F s → (B.cone s).IsUnimodularBasis R ∧
      {t | t ∈ (B.cone s).positiveOrthant ∧ ψ (B.cone s) t = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support l t} = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan R := by
    intro s l
    by_cases h : s ∈ B.charts ∧ l ∈ F s
    · obtain ⟨R, hR⟩ := (hF s h.1).2.2.2 l h.2
      exact ⟨R, fun _ _ => hR⟩
    · exact ⟨∅, fun a b => absurd ⟨a, b⟩ h⟩
  choose R hR using h2
  exact ⟨F, R, fun s hs => ⟨(hF s hs).1, (hF s hs).2.1, (hF s hs).2.2.1, fun l hl => hR s l hs hl⟩⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coeff_eq_of_linearIndependent {R : Finset (ℕ → ℚ)} (hli : LinearIndependent ℚ (fun r : R => (r : ℕ → ℚ)))
    {g h : (ℕ → ℚ) → ℚ} (he : ∑ r ∈ R, g r • r = ∑ r ∈ R, h r • r) : ∀ r ∈ R, g r = h r := by
  intro r hr
  have h0 : ∑ r ∈ R, (g r - h r) • r = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, he, sub_self]
  have := Fintype.linearIndependent_iff.1 hli (fun r => g r - h r)
    (by rw [Finset.sum_coe_sort R (fun r => (g r - h r) • r)]; exact h0) ⟨r, hr⟩
  simpa [sub_eq_zero] using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.sum_mul_sub_smul {R : Finset (ℕ → ℚ)} (c1 c2 : (ℕ → ℚ) → ℚ) (d : ℚ) :
    ∑ r ∈ R, (d * (c2 r - c1 r)) • r = d • (∑ r ∈ R, c2 r • r - ∑ r ∈ R, c1 r • r) := by
  rw [← Finset.sum_sub_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro r _; rw [← sub_smul, smul_smul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.sum_sub_mul_smul {R : Finset (ℕ → ℚ)} (c a : (ℕ → ℚ) → ℚ) (k : ℚ) :
    ∑ r ∈ R, (c r - k * a r) • r = ∑ r ∈ R, c r • r - k • ∑ r ∈ R, a r • r := by
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro r _; rw [smul_smul, ← sub_smul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.sum_add_mul_smul {R : Finset (ℕ → ℚ)} (b a : (ℕ → ℚ) → ℚ) (k : ℚ) :
    ∑ r ∈ R, (b r + k * a r) • r = ∑ r ∈ R, b r • r + k • ∑ r ∈ R, a r • r := by
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro r _; rw [smul_smul, ← add_smul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.exists_piece_attaining {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M} (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.IsValidAtlasWithFullCones B) {ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone → (ℕ → ℚ) → ℚ}
    {F : Finset (Submonoid M) → Finset (ℕ → ℚ)} {R : Finset (Submonoid M) → (ℕ → ℚ) → Finset (ℕ → ℚ)}
    (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsPiecewiseLinearData B ψ F R) {v : M →* Multiplicative ℕ}
    (hv : ∀ s ∈ B.charts, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat v ∈ LinearMap.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.chainLinearMap B s) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsFullChain B s) (u : M →* Multiplicative ℕ) :
    ∃ s l x, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsFullChain B s ∧ l ∈ F s ∧ x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan (R s l) ∧ ∀ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat u m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support (B.rationalEvaluation s m) x := by
  classical
  obtain ⟨hfin, -, -, -, -, hloc, -, -⟩ := hB.1
  have hl : ∀ k : ℕ, ∃ l, l ∈ F (B.locate (u ^ k * v)).1 ∧
      ψ (B.cone (B.locate (u ^ k * v)).1) (B.locate (u ^ k * v)).2 =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone (B.locate (u ^ k * v)).1).support l (B.locate (u ^ k * v)).2 :=
    fun k => (hD _ (hloc _).1).2.2.1 _ (hloc _).2.1.2
  choose lk hlk using hl
  let T : Finset (Finset (Submonoid M) × (ℕ → ℚ)) :=
    hfin.toFinset.biUnion (fun s => (F s).image (fun l => (s, l)))
  let f : ℕ → T := fun k => ⟨((B.locate (u ^ k * v)).1, lk k), Finset.mem_biUnion.2
    ⟨_, hfin.mem_toFinset.2 (hloc _).1, Finset.mem_image.2 ⟨lk k, (hlk k).1, rfl⟩⟩⟩
  obtain ⟨⟨⟨s, l⟩, hyT⟩, hinf⟩ := Finite.exists_infinite_fiber f
  have hK : ∀ k ∈ f ⁻¹' {⟨(s, l), hyT⟩}, (B.locate (u ^ k * v)).1 = s ∧ lk k = l := by
    intro k hk
    have h := congrArg Subtype.val (Set.mem_singleton_iff.1 (Set.mem_preimage.1 hk))
    exact Prod.mk.inj h
  have hP : ∀ k ∈ f ⁻¹' {⟨(s, l), hyT⟩}, s ∈ B.charts ∧ l ∈ F s ∧ (B.locate (u ^ k * v)).2 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan (R s l) ∧
      ∀ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat (u ^ k * v) m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support (B.rationalEvaluation s m) (B.locate (u ^ k * v)).2 := by
    intro k hk
    obtain ⟨h1, h2⟩ := hK k hk
    have hs' := hloc (u ^ k * v)
    have hlk' := hlk k
    rw [h1] at hs' hlk'
    rw [h2] at hlk'
    refine ⟨hs'.1, hlk'.1, ?_, hs'.2.2.2⟩
    rw [← ((hD s hs'.1).2.2.2 l hlk'.1).2]
    exact ⟨hs'.2.1.2, hlk'.2⟩
  have hinf' := Set.infinite_coe_iff.1 hinf
  obtain ⟨k1, hk1⟩ := hinf'.nonempty
  obtain ⟨k2, hk2, hlt⟩ := hinf'.exists_gt k1
  obtain ⟨hsch, hlF, ⟨c1, hc1, he1⟩, hv1⟩ := hP k1 hk1
  obtain ⟨-, -, ⟨c2, hc2, he2⟩, hv2⟩ := hP k2 hk2
  have hUni := ((hD s hsch).2.2.2 l hlF).1
  set t1 := (B.locate (u ^ k1 * v)).2
  set t2 := (B.locate (u ^ k2 * v)).2
  have hpos1 : t1 ∈ (B.cone s).positiveOrthant := by
    rw [he1]; exact (((hD s hsch).2.2.2 l hlF).2 ▸ (show (∑ r ∈ R s l, c1 r • r) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan (R s l) from
      ⟨c1, hc1, rfl⟩)).1
  have hpos2 : t2 ∈ (B.cone s).positiveOrthant := by
    rw [he2]; exact (((hD s hsch).2.2.2 l hlF).2 ▸ (show (∑ r ∈ R s l, c2 r • r) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan (R s l) from
      ⟨c2, hc2, rfl⟩)).1
  set d : ℚ := (k2 : ℚ) - k1
  have hd : 0 < d := by simp only [d]; exact sub_pos.2 (by exact_mod_cast hlt)
  set x : ℕ → ℚ := d⁻¹ • (t2 - t1)
  set a : (ℕ → ℚ) → ℚ := fun r => d⁻¹ * (c2 r - c1 r)
  have hxa : x = ∑ r ∈ R s l, a r • r := by
    simp only [x, a]; rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.sum_mul_sub_smul, ← he1, ← he2]
  have hvk : ∀ (k : ℕ) (m : M), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat (u ^ k * v) m = k * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat u m + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat v m := by
    intro k m; rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat_pow]
  have hxu : ∀ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat u m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support (B.rationalEvaluation s m) x := by
    intro m
    simp only [x]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearForm_smul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearForm_sub, ← hv1 m, ← hv2 m, hvk, hvk]
    field_simp
    ring
  set y : ℕ → ℚ := t1 - (k1 : ℚ) • x
  have hyv : ∀ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat v m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support (B.rationalEvaluation s m) y := by
    intro m
    simp only [y]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearForm_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearForm_smul, ← hv1 m, ← hxu m, hvk]; ring
  have hfull : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsFullChain B s := hv s hsch ⟨y, funext fun m => (hyv m).symm⟩
  have hx0 : ∀ j ∉ (B.cone s).support, x j = 0 := by
    intro j hj; simp [x, hpos1.1 j hj, hpos2.1 j hj]
  have hy0 : ∀ j ∉ (B.cone s).support, y j = 0 := by
    intro j hj; simp [y, hpos1.1 j hj, hx0 j hj]
  set b : (ℕ → ℚ) → ℚ := fun r => c1 r - k1 * a r
  have hyb : y = ∑ r ∈ R s l, b r • r := by
    simp only [y, b]; rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.sum_sub_mul_smul, ← he1, ← hxa]
  have hcoef : ∀ k ∈ f ⁻¹' {⟨(s, l), hyT⟩}, ∀ r ∈ R s l, 0 ≤ b r + k * a r := by
    intro k hk r hr
    obtain ⟨-, -, ⟨ck, hck, hek⟩, hvk'⟩ := hP k hk
    have htk : (B.locate (u ^ k * v)).2 = y + (k : ℚ) • x := by
      apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates_unique hB.1 hsch (by rw [hek]; exact (((hD s hsch).2.2.2 l hlF).2 ▸
        (show (∑ r ∈ R s l, ck r • r) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan (R s l) from ⟨ck, hck, rfl⟩)).1.1)
        (fun j hj => by simp [hy0 j hj, hx0 j hj])
      intro m
      rw [← hvk' m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearForm_add, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearForm_smul, ← hyv m, ← hxu m, hvk]; ring
    have heq : ∑ r ∈ R s l, ck r • r = ∑ r ∈ R s l, (b r + k * a r) • r := by
      rw [← hek, htk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.sum_add_mul_smul, ← hyb, ← hxa]
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coeff_eq_of_linearIndependent hUni.2.2.1 heq r hr]
    exact hck r hr
  have ha : ∀ r ∈ R s l, 0 ≤ a r := by
    intro r hr
    by_contra hneg
    push Not at hneg
    obtain ⟨k, hkK, hk⟩ := hinf'.exists_gt ⌈b r / (-a r)⌉₊
    have h1 := hcoef k hkK r hr
    have h2 : b r / (-a r) < k := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hk)
    rw [div_lt_iff₀ (by linarith)] at h2
    nlinarith
  exact ⟨s, l, x, hfull, hlF, ⟨a, ha, hxa⟩, hxu⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.PiecewiseLinearData

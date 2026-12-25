# Proof guide for preprint 1.0

[Article](https://doi.org/10.5281/zenodo.25626824) · [Statement file](Challenge.lean) · [Solution entry point](Solution.lean)

A theorem may serve several arguments. The list covers 146 distinct theorems and lemmas. Cross-multiplied inequalities avoid division at zero. The estimates about limits include uniform neighbourhoods and explicit tolerances.

## Theorem 1

Simultaneous comparison, exponential gap and individual strictness.

- [`Metered.simultaneous`](Challenge.lean#L424)
- [`Metered.separated`](Challenge.lean#L429)
- [`Rates.compare_counts`](Challenge.lean#L363)
- [`Shield.safe_le`](Challenge.lean#L124)
- [`Shield.le_possible`](Challenge.lean#L126)
- [`Shield.common_le`](Challenge.lean#L125)
- [`MainResults.separated`](Challenge.lean#L765)
- [`Density.parameters`](Challenge.lean#L408)
- [`Shield.include_count`](Challenge.lean#L122)
- [`Rates.lower_rate`](Challenge.lean#L359)
- [`Density.choose_threshold`](Challenge.lean#L405)

## Theorem 2, (2)–(3)

One-sided reversals near the diagonal.

- [`Near.obstruction`](Challenge.lean#L643)
- [`Stability.common_drop`](Challenge.lean#L634)
- [`Stability.possible_drop`](Challenge.lean#L636)
- [`Difference.missing`](Challenge.lean#L479)
- [`Difference.extra`](Challenge.lean#L481)
- [`MainResults.nearby`](Challenge.lean#L772)
- [`Examples.twice`](Challenge.lean#L818)
- [`Shield.common_bound`](Challenge.lean#L130)
- [`Shield.common_anti`](Challenge.lean#L127)
- [`Shield.possible_anti`](Challenge.lean#L128)
- [`Shield.possible_bound`](Challenge.lean#L129)

## Theorem 2 (4), the adjacent case and §6 final counting identity

Matching orders for both directed differences.

- [`Sharp.scale`](Challenge.lean#L731)
- [`Thin.lower`](Challenge.lean#L719)
- [`Markers.thin`](Challenge.lean#L172)
- [`Markers.thin_rev`](Challenge.lean#L175)
- [`Lipschitz.upper`](Challenge.lean#L711)
- [`MainResults.nearby`](Challenge.lean#L772)
- [`Examples.adjacent`](Challenge.lean#L809)
- [`Examples.balance`](Challenge.lean#L807)
- [`Explicit.both`](Challenge.lean#L852)

## Theorem 3 and Proposition 6

Uniform survival for all safe words and the individual model.

- [`Metered.safe_lower`](Challenge.lean#L455)
- [`Metered.uniform_lower`](Challenge.lean#L458)
- [`Metered.lower`](Challenge.lean#L453)
- [`Metered.long_lower`](Challenge.lean#L395)
- [`Short.verified_short_bound`](Challenge.lean#L442) from `Short.short_bound`
- [`Metered.parameter_choice`](Challenge.lean#L418)
- [`Metered.setup`](Challenge.lean#L420)
- [`Density.choose_size`](Challenge.lean#L400)
- [`Metered.Conditions.fits`](Challenge.lean#L385)
- [`Short.verified_segment_bound`](Challenge.lean#L438) from `Short.segment_bound`

## §2 Lemma 4

Weighted crossings and reverse chronological grouping.

- [`WordModel.success_iff`](Challenge.lean#L47)
- [`WordModel.existsUnique_trace`](Challenge.lean#L48)
- [`Flux.envelope`](Challenge.lean#L281)
- [`Flux.safe`](Challenge.lean#L287)
- [`Shield.safe_every`](Challenge.lean#L121)
- [`Companion.crossings`](Challenge.lean#L794)
- [`Flux.span_blocks`](Challenge.lean#L257)
- [`Flux.peak_bound`](Challenge.lean#L273)
- [`Flux.persist`](Challenge.lean#L269)
- [`Flux.window_demand`](Challenge.lean#L259)
- [`Flux.recent_full`](Challenge.lean#L252)
- [`Flux.arithmetic`](Challenge.lean#L263)
- [`Flux.cut`](Challenge.lean#L236)
- [`Flux.recent_zero`](Challenge.lean#L250)
- [`Flux.recent_step`](Challenge.lean#L248)

## §3 Lemma 5 and Proposition 6

Admissible block count and arbitrary lengths.

- [`Tail.violation_bound`](Challenge.lean#L199)
- [`Metered.half`](Challenge.lean#L350)
- [`Metered.many`](Challenge.lean#L386)
- [`Rates.cost_block`](Challenge.lean#L357)
- [`Metered.good_product`](Challenge.lean#L302)
- [`Metered.padded`](Challenge.lean#L388)
- [`Metered.subword`](Challenge.lean#L392)
- [`Companion.admissible`](Challenge.lean#L789)
- [`Companion.delete`](Challenge.lean#L787)
- [`Tail.moment`](Challenge.lean#L182)
- [`Tail.coefficient`](Challenge.lean#L195)
- [`Tail.bound`](Challenge.lean#L185)
- [`Metered.invalid_bound`](Challenge.lean#L344)
- [`Metered.reserve_exists`](Challenge.lean#L342)
- [`Metered.geometric`](Challenge.lean#L347)
- [`Metered.block_lower`](Challenge.lean#L306)
- [`Tail.gamma_pos`](Challenge.lean#L194)
- [`Metered.large_scale`](Challenge.lean#L343)
- [`Metered.allowed`](Challenge.lean#L332)
- [`Tail.rate_pos`](Challenge.lean#L193)
- [`Rates.pad_lower`](Challenge.lean#L369)
- [`BlockLower.product_bound`](Challenge.lean#L207)
- [`Metered.outside`](Challenge.lean#L330)
- [`Metered.ratio_lt`](Challenge.lean#L338)

## §4 Lemma 7

Feasible blocks bound the union over all long meters.

- [`BlockCount.pollak_bound`](Challenge.lean#L88)
- [`BlockCount.relaxed_bound`](Challenge.lean#L94)
- [`Shield.upper`](Challenge.lean#L131)
- [`BlockCount.block_bound`](Challenge.lean#L97)
- [`Metered.upper`](Challenge.lean#L309)

## §4 proof of Theorem 1

Initial lengths, empty street capacity and strictness witness.

- [`WordModel.count_initial`](Challenge.lean#L53)
- [`WordModel.strict_short_iff`](Challenge.lean#L66)
- [`WordModel.constant_witness`](Challenge.lean#L60)
- [`Shield.initial`](Challenge.lean#L135)
- [`Shield.full`](Challenge.lean#L137)
- [`WordModel.early_image`](Challenge.lean#L49)
- [`WordModel.success_of_short`](Challenge.lean#L51)
- [`WordModel.impossible`](Challenge.lean#L64)
- [`WordModel.success_of_low`](Challenge.lean#L57)
- [`WordModel.count_short`](Challenge.lean#L52)
- [`WordModel.comparison_zero`](Challenge.lean#L71)
- [`WordModel.count_strict_short`](Challenge.lean#L62)
- [`WordModel.first_capacity`](Challenge.lean#L58)
- [`WordModel.displacement`](Challenge.lean#L55)
- [`Shield.common_initial`](Challenge.lean#L133)
- [`Shield.possible_initial`](Challenge.lean#L134)
- [`WordModel.comparison_full`](Challenge.lean#L68)
- [`WordModel.count_zero`](Challenge.lean#L65)

## §5 Theorem 8 and (17)

Uniform continuity in probability for the entire interval.

- [`Barrier.below`](Challenge.lean#L499)
- [`Barrier.same`](Challenge.lean#L502)
- [`Screen.probability`](Challenge.lean#L561)
- [`Negative.correlation`](Challenge.lean#L584)
- [`Bands.bound`](Challenge.lean#L596)
- [`Far.bound`](Challenge.lean#L541)
- [`Pad.bound`](Challenge.lean#L574)
- [`Windows.bound`](Challenge.lean#L609)
- [`Pairs.bound`](Challenge.lean#L515)
- [`Locality.subset`](Challenge.lean#L529)
- [`Small.choose`](Challenge.lean#L618)
- [`Stability.stable`](Challenge.lean#L630)
- [`Companion.clear`](Challenge.lean#L800)
- [`Continuity.finite`](Challenge.lean#L863)
- [`Screen.blocks`](Challenge.lean#L555)
- [`Windows.up`](Challenge.lean#L608)
- [`Screen.nonneg`](Challenge.lean#L560)
- [`Screen.below`](Challenge.lean#L559)

## §5 Theorem 8, (16)

Linear modulus on interior intervals via a block transposition.

- [`Capacity.bound`](Challenge.lean#L663)
- [`Preserve.clear`](Challenge.lean#L654)
- [`Preserve.high`](Challenge.lean#L656)
- [`Swap.bound`](Challenge.lean#L673)
- [`Layers.cover`](Challenge.lean#L688)
- [`Layers.estimate`](Challenge.lean#L690)
- [`Series.bound`](Challenge.lean#L696)
- [`Lipschitz.upper`](Challenge.lean#L711)
- [`Continuity.linear`](Challenge.lean#L875)
- [`Continuity.summable`](Challenge.lean#L874)
- [`Lipschitz.layer_bound`](Challenge.lean#L706)

## §6 (18) and the two containments

Prior short-word containment, sufficient direction, with integer endpoints.

- [`Inclusion.short`](Challenge.lean#L744)
- [`Metered.short_common`](Challenge.lean#L750)
- [`Metered.short_single`](Challenge.lean#L752)

## §6 Proposition 9 and both critical ratios

Positive parts of the gaps at the two boundaries.

- [`Metered.boundary`](Challenge.lean#L754)
- [`Threshold.critical`](Challenge.lean#L883)
- [`Threshold.below`](Challenge.lean#L890)
- [`Threshold.above`](Challenge.lean#L896)

## §6 Lemma 10

Positive fraction of long-only words by four distinguished cars.

- [`Markers.lower`](Challenge.lean#L158)
- [`GapCost.lower`](Challenge.lean#L470)
- [`Difference.positive`](Challenge.lean#L486)
- [`Explicit.four`](Challenge.lean#L847)
- [`Explicit.constant_pos`](Challenge.lean#L846)
- [`Explicit.exists_survival`](Challenge.lean#L843)
- [`Explicit.constant_eq`](Challenge.lean#L845)
- [`Markers.verified_table`](Challenge.lean#L147) from `Markers.table`
- [`Markers.verified_table_rev`](Challenge.lean#L161) from `Markers.table_rev`

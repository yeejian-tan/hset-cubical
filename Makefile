# needs the fork with the SQFILL builtin (plain agda fails with NoSuchBuiltinName)
AGDA ?= agda-cubical-uip-dev

# Example/ (--cubical=uip) needs the cubical library without glue and a
# standard library whose modules are --cubical-compatible.  The development
# stdlib uses --without-K, so .libs/ holds a copy with the flag swapped.
CUBICAL_LIB ?= $(HOME)/.config/agda/cubical-no-glue/cubical.agda-lib
STDLIB_DIR  ?= $(HOME)/.config/agda/agda-stdlib
LIBS = .libs/libraries

# appended to index.html in Agda's own markup: Example.Everything is a separate
# root (--cubical=uip), so Everything.agda cannot import it
EXAMPLES_LINK = <a class="Comment">-- Examples (a separate root, --cubical=uip): a presheaf CwF with</a>\n<a class="Comment">-- computational UIP, taken from BiSikkel.</a>\n<a class="Keyword">import</a> <a href="Example.Everything.html" class="Module">Example.Everything</a>\n\n

generate: $(LIBS)
	rm -rf html
	$(AGDA) Everything.agda -i. --html --html-dir=html -vhtml:0
	$(AGDA) Example/Everything.agda --library-file=$(LIBS) --html --html-dir=html -vhtml:0
	sed 's|</pre></body>|$(EXAMPLES_LINK)</pre></body>|' html/Everything.html > html/index.html

$(LIBS):
	rm -rf .libs && mkdir -p .libs/stdlib
	git -C $(STDLIB_DIR) archive HEAD | tar -x -C .libs/stdlib
	grep -rl -- '--without-K' .libs/stdlib/src | xargs sed -i 's/--without-K/--cubical-compatible/'
	printf '%s\n' $(CUBICAL_LIB) $(CURDIR)/.libs/stdlib/standard-library.agda-lib > $(LIBS)

.PHONY: generate

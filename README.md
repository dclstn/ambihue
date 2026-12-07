# ambihue

Makes Philips Hue lights follow the colours of a Philips Ambilight TV.

The TV already works out the colours at the edges of the picture. ambihue reads them over your network and sends them to your Hue lights, so it works with every input and app. When you stop it, switch Ambilight off, or put the TV in standby, the lights go back to how they were.

It's one Python file with no dependencies, made to run on a Raspberry Pi or any Linux machine that stays on.

## You need

- A Philips Android TV or Google TV with Ambilight
- A Hue bridge and colour lights
- Python 3.9 or newer, on the same network as both

## Setup

1. Get the script.

   ```bash
   git clone https://github.com/dclstn/ambihue.git
   cd ambihue
   ```

2. Turn the TV on and run setup.

   ```bash
   python3 ambihue.py setup
   ```

   It finds the TV and the bridge on your network by itself, then walks you through three things:

   - Type the PIN that appears on the TV.
   - Press the round button on the Hue bridge.
   - Pick your lights. Each one blinks, and you say which side of the TV it's on.

3. Start syncing. Ctrl+C stops it.

   ```bash
   python3 ambihue.py run
   ```

## Settings

Add options to `run` to change how it looks, and add `--save` to keep them for next time:

```bash
python3 ambihue.py run --brightness 0.5 --min-brightness 0.2 --save
```

| Option | What it does | Default |
|---|---|---|
| `--brightness` | Light level for a bright picture, 0 to 1 | 1 |
| `--min-brightness` | Light level for a dark picture, 0 to 1 | 0 |
| `--saturation` | Colour strength. 1 is the TV's raw colours | 2.5 |
| `--cut` | How big a change (0 to 255) counts as a scene cut and is shown at once | 30 |
| `--drift` | Seconds between updates for smaller changes | 3 |
| `--smooth` | Seconds of averaging for smaller changes | 1.5 |
| `--deadzone` | Changes smaller than this (0 to 255) are skipped | 4 |
| `--fps` | Times per second the TV is read | 20 |

`python3 ambihue.py run --help` lists the rest.

For lights that react as fast as Hue allows, at the cost of more flicker:

```bash
python3 ambihue.py run --fps 60 --smooth 0 --drift 0.1 --deadzone 3 --no-group --save
```

## Good to know

- **Changing addresses.** If your router gives the TV or bridge a new address, ambihue finds it again by itself, even while running. The bridge is found by name over mDNS, which Raspberry Pi OS supports out of the box. Elsewhere, install `avahi-daemon` and `libnss-mdns`.
- **Speed.** Hue takes about 10 light commands a second, so the lights trail the TV's own LEDs by a few tenths of a second. More lights means slower updates for each.
- **Your TV stays as it is.** Apart from pairing, ambihue only reads from the TV.
- **Other commands.** `peek` prints the live TV colours, `lights` lists your Hue lights, and `pair-tv` or `pair-hue` redo one pairing.
- **Tested on** a Philips 65OLED708 (2023) and a square Hue bridge. TV pairing is the least tested step, so please open an issue if it fails.

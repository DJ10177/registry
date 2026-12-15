# Deploying the Evermore registry to Render (free) with a Neon database

Render's free web service wipes its disk on every restart, so your data lives in a free
Neon PostgreSQL database instead. The app switches to the database automatically when it
sees a `DATABASE_URL` setting. Without it (on your own computer) it works exactly as before.

Files in this folder (upload all of them except this guide, which is optional):

| File | What it is |
|---|---|
| `evermore_wedding_registry_premium.py` | Your app, now able to store data in PostgreSQL |
| `requirements.txt` | The two Python packages Render must install |
| `render.yaml` | Tells Render how to build and run the app |
| `.gitignore` | Stops your local data being uploaded by accident |

Render deploys from a Git repository (GitHub or GitLab). It cannot take file uploads
directly, so step 3 puts the files on GitHub first.

## 1. Create the free database (Neon)

1. Sign up at neon.com (no credit card needed) and create a project.
2. If you can choose a region, pick Europe (Frankfurt), the same area as the Render region in `render.yaml`.
3. On the project dashboard click **Connect** and copy the connection string. It starts with
   `postgresql://` and ends with something like `?sslmode=require`. Keep it secret: it is the
   password to all your data. This is your `DATABASE_URL`.

## 2. (Optional) Bring over the gifts you added while testing locally

Skip this if you are happy to start fresh. Otherwise, on your computer, in the folder that
holds your existing `registry.json`:

    pip install -r requirements.txt
    set DATABASE_URL=postgresql://...your Neon string...        (Windows: use "set"; Mac/Linux: use "export")
    python evermore_wedding_registry_premium.py --migrate-to-db

It copies `registry.json` and your `registry_images` folder into the database. If the database
already has data it refuses; add `--force` to overwrite it.

## 3. Put the files on GitHub

1. Create a free account at github.com and make a **new private repository** (for example `evermore-registry`).
2. On the repository page choose **Add file, then Upload files**, and drag in
   `evermore_wedding_registry_premium.py`, `requirements.txt`, `render.yaml` and `.gitignore`.
3. Click **Commit changes**.

Never upload `registry.json` or `registry_images`: they contain your guests' and your account data.

## 4. Create the service on Render

1. Sign up at render.com and click **New, then Blueprint**.
2. Connect your GitHub account and choose the repository.
3. Render reads `render.yaml` and asks for `DATABASE_URL`. Paste your Neon connection string.
4. Click **Apply**. The first build takes a few minutes. When it says **Live**, open the
   address shown at the top of the service page (for example `https://evermore-registry.onrender.com`).

If you would rather click through manually (New, then Web Service): Runtime **Python**,
Build command `pip install -r requirements.txt`, Start command
`python evermore_wedding_registry_premium.py`, Instance type **Free**, and add environment
variables `DATABASE_URL` (your Neon string) and `PYTHON_VERSION` = `3.13.5`.

Render supplies the web address and port automatically, and the app picks them up. If you
later add your own domain, also set an environment variable `WR_PUBLIC_URL` to
`https://your-domain`.

## 5. Check it really keeps your data

1. Open the site, sign up, and add a gift.
2. In the Render dashboard open your service and choose **Manual Deploy, then Clear build cache & deploy** (or Restart).
3. Reload the site and log in again. Your gift and its picture should still be there.

## 6. Stop guests waiting a minute for the site to wake up

Render puts a free service to sleep after 15 minutes without visitors, and the next visitor
waits up to a minute. A free uptime monitor (for example UptimeRobot) that requests
`https://your-address.onrender.com/` every 5 to 10 minutes keeps it awake. This is a
workaround, not a guarantee. Free services can also be restarted by Render at any time,
which is safe now because every change is saved to the database immediately.

## 7. Updating the app later

Edit or re-upload the file on GitHub and commit. Render rebuilds and redeploys automatically.

## Good to know

* **Payments are still test mode.** Guests can only use the fake test cards. Do not send the
  link to real guests until `process_payment()` is connected to a real provider.
* **Link previews may behave differently online.** Some shops treat cloud servers differently
  from a home connection. If a link that worked at home shows "This shop blocked the request"
  on Render, that is why. Test your real product links before you rely on it.
* **Back up your data.** Use the orders download in the admin page regularly. You can also
  export the database with `pg_dump` using your Neon connection string.
* **Keep one copy running.** Do not scale the service to more than one instance.

## Troubleshooting

* **Build fails on `psycopg`**: check the `PYTHON_VERSION` setting is `3.13.5`.
* **Logs say "Could not connect to the database"**: `DATABASE_URL` is missing, mistyped, or
  has stray spaces. Paste it again in Render under **Environment**.
* **Site hangs for up to a minute on the first visit**: the free service was asleep (step 6).
* **A link says "Could not reach that page"**: open **Logs** in Render. The app prints the real
  reason on a line starting with `[preview]`.
